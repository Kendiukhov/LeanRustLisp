use clap::{Parser, Subcommand};
use cli::expand::{expand_source_with_imports, load_macros_from_source, ExpandMode};
use cli::package_manager::{self, BuildOptions};
use cli::{compiler, driver, repl};
use frontend::macro_expander::MacroBoundaryPolicy;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Parser, Debug)]
#[command(version, about, long_about = None)]
struct Cli {
    #[command(subcommand)]
    command: Option<Commands>,

    /// Source file to run (interprets)
    #[arg(required = false)]
    file: Option<String>,

    /// Show expanded macro syntax (legacy, prints during processing)
    #[arg(long, conflicts_with_all = ["expand_1", "expand_full", "trace_expand"])]
    show_expanded: bool,

    /// Print macro expansion trace during normal processing
    #[arg(long)]
    trace_macros: bool,

    /// Print one-step macro expansion for each top-level form
    #[arg(long, requires = "file", conflicts_with_all = ["show_expanded", "expand_full", "trace_expand"])]
    expand_1: bool,

    /// Print fully expanded syntax for each top-level form
    #[arg(long, requires = "file", conflicts_with_all = ["show_expanded", "expand_1", "trace_expand"])]
    expand_full: bool,

    /// Print expanded syntax plus macro trace
    #[arg(long, requires = "file", conflicts_with_all = ["show_expanded", "expand_1", "expand_full"])]
    trace_expand: bool,

    /// Enable panic-free profile (reject interior mutability)
    #[arg(long)]
    panic_free: bool,

    /// Downgrade macro boundary violations (unsafe/classical expansions) to warnings
    #[arg(long)]
    macro_boundary_warn: bool,

    /// Require axiom declarations to include at least one tag (classical/unsafe)
    #[arg(long)]
    require_axiom_tags: bool,

    /// Allow redefinition of existing names (unsafe; disables prelude freeze guard)
    #[arg(long)]
    allow_redefine: bool,

    /// Allow codegen/run of axiom-dependent definitions (unsafe; may panic at runtime)
    #[arg(long)]
    allow_axioms: bool,

    /// Definitional equality fuel (defaults to 100_000 unless LRL_DEFEQ_FUEL is set).
    /// Overrides LRL_DEFEQ_FUEL for this run (diagnostics report the active source).
    #[arg(long)]
    defeq_fuel: Option<usize>,
}

#[derive(Subcommand, Debug)]
enum Commands {
    /// Create a new LRL package scaffold
    New {
        /// Package name
        name: String,
        /// Optional destination path (defaults to ./<name>)
        #[arg(short, long)]
        path: Option<String>,
    },
    /// Build workspace/package using lrl.toml + lrl.lock
    Build {
        /// Require lockfile and fail if stale
        #[arg(long)]
        locked: bool,
        /// Enable release lockfile policy
        #[arg(long)]
        release: bool,
    },
    /// Run a workspace member or a single .lrl file
    Run {
        /// Package name/label or file path
        target: Option<String>,
        /// Select execution backend for single-file runs
        #[arg(long, value_enum, default_value_t = compiler::BackendMode::Dynamic)]
        backend: compiler::BackendMode,
    },
    /// Check a source file without evaluation or native code generation
    Check { file: String },
    /// Run Rust test suite from current workspace directory
    Test,
    /// Remove package manager build cache artifacts
    Clean,
    /// Compile a file to Rust
    Compile {
        file: String,
        /// Output binary path
        #[arg(short, long)]
        output: Option<String>,
        /// Select codegen backend
        #[arg(long, value_enum, default_value_t = compiler::BackendMode::Auto)]
        backend: compiler::BackendMode,
    },
    /// Compile a file to Rust using the typed-backend prelude only
    CompileTyped {
        file: String,
        /// Output binary path
        #[arg(short, long)]
        output: Option<String>,
    },
    /// Compile a file to Rust via MIR
    CompileMir {
        file: String,
        /// Select codegen backend
        #[arg(long, value_enum, default_value_t = compiler::BackendMode::Auto)]
        backend: compiler::BackendMode,
    },
}

/// Stack size of the thread that runs the compiler. Elaboration, kernel checking and MIR
/// lowering recurse over terms; unary `Nat` literals (`300` is `succ` applied 300 times) make
/// deep terms out of small programs, and the default main-thread stack overflowed on a literal
/// of 300 (the process aborted with "thread 'main' has overflowed its stack"). The memory is
/// reserved, not committed, so a large value costs nothing for small programs.
const COMPILER_STACK_SIZE: usize = 1 << 30;

fn main() {
    let worker = std::thread::Builder::new()
        .name("lrl".to_string())
        .stack_size(COMPILER_STACK_SIZE)
        .spawn(run_cli);
    match worker {
        Ok(handle) => {
            if handle.join().is_err() {
                // The panic message has already been printed by the panic hook; use the
                // exit status of a panicking Rust program.
                std::process::exit(101);
            }
        }
        // Spawning a thread can only fail if the OS refuses the stack; run on this thread.
        Err(_) => run_cli(),
    }
}

fn run_cli() {
    let cli = Cli::parse();

    if let Err(err) = cli::configure_defeq_fuel(cli.defeq_fuel) {
        match cli.defeq_fuel {
            Some(fuel) => {
                eprintln!(
                    "Invalid --defeq-fuel value ({}): {:?}. Provide a positive integer.",
                    fuel, err
                );
            }
            None => {
                eprintln!(
                    "Invalid LRL_DEFEQ_FUEL value: {:?}. Provide a positive integer.",
                    err
                );
            }
        }
        std::process::exit(2);
    }

    let compile_options = |backend| compiler::CompileOptions {
        trace_macros: cli.trace_macros,
        panic_free: cli.panic_free,
        require_axiom_tags: cli.require_axiom_tags,
        macro_boundary_warn: cli.macro_boundary_warn,
        allow_redefine: cli.allow_redefine,
        allow_axioms: cli.allow_axioms,
        backend,
    };

    match &cli.command {
        Some(Commands::Check { file }) => {
            if compiler::check_file(file, compile_options(compiler::BackendMode::Dynamic)).is_err()
            {
                std::process::exit(1);
            }
        }
        Some(Commands::New { name, path }) => {
            let cwd = std::env::current_dir().expect("failed to get current directory");
            let explicit_path = path.as_ref().map(PathBuf::from);
            match package_manager::scaffold_new_package(&cwd, name, explicit_path.as_deref()) {
                Ok(created) => {
                    println!("Created package at {}", created.display());
                }
                Err(err) => {
                    eprintln!("{}", err);
                    std::process::exit(1);
                }
            }
        }
        Some(Commands::Build { locked, release }) => {
            let cwd = std::env::current_dir().expect("failed to get current directory");
            let options = BuildOptions {
                release: *release,
                locked: *locked,
            };
            match package_manager::build_workspace(&cwd, options) {
                Ok(report) => {
                    println!(
                        "Build finished. built={} skipped={} lockfile_updated={}",
                        report.built.len(),
                        report.skipped.len(),
                        report.lockfile_updated
                    );
                    if !report.built.is_empty() {
                        println!("Built packages: {}", report.built.join(", "));
                    }
                    if !report.skipped.is_empty() {
                        println!("Skipped packages: {}", report.skipped.join(", "));
                    }
                }
                Err(err) => {
                    eprintln!("{}", err);
                    std::process::exit(1);
                }
            }
        }
        Some(Commands::Run { target, backend }) => {
            let cwd = std::env::current_dir().expect("failed to get current directory");
            let run_compile_options = compile_options(*backend);
            let result = match target {
                // A file target (not a directory: `run app` inside a workspace names the package
                // `app`, whose directory also exists).
                Some(value) if value.ends_with(".lrl") || Path::new(value).is_file() => {
                    package_manager::run_workspace_file(Path::new(value), run_compile_options)
                }
                Some(_) if *backend != compiler::BackendMode::Dynamic => Err(anyhow::anyhow!(
                    "run --backend {} is currently only supported for direct .lrl file targets",
                    format!("{:?}", backend).to_lowercase()
                )),
                Some(value) => package_manager::run_workspace_package(&cwd, Some(value.as_str())),
                None if *backend != compiler::BackendMode::Dynamic => Err(anyhow::anyhow!(
                    "run --backend {} is currently only supported for direct .lrl file targets",
                    format!("{:?}", backend).to_lowercase()
                )),
                None => package_manager::run_workspace_package(&cwd, None),
            };
            if let Err(err) = result {
                eprintln!("{}", err);
                std::process::exit(1);
            }
        }
        Some(Commands::Test) => {
            let cwd = std::env::current_dir().expect("failed to get current directory");
            if let Err(err) = package_manager::run_workspace_tests(&cwd) {
                eprintln!("{}", err);
                std::process::exit(1);
            }
        }
        Some(Commands::Clean) => {
            let cwd = std::env::current_dir().expect("failed to get current directory");
            if let Err(err) = package_manager::clean_workspace(&cwd) {
                eprintln!("{}", err);
                std::process::exit(1);
            }
        }
        Some(Commands::Compile {
            file,
            output,
            backend,
        }) => {
            let options = compile_options(*backend);
            // Diagnostics are printed by the compiler; a failed compilation (rejected
            // program, backend refusal, rustc failure) only needs the exit status.
            if compiler::compile_file(file, output.clone(), options).is_err() {
                std::process::exit(1);
            }
        }
        Some(Commands::CompileTyped { file, output }) => {
            let options = compile_options(compiler::BackendMode::Typed);
            if compiler::compile_file(file, output.clone(), options).is_err() {
                std::process::exit(1);
            }
        }
        Some(Commands::CompileMir { file, backend }) => {
            let options = compile_options(*backend);
            if compiler::compile_file_to_mir(file, options).is_err() {
                std::process::exit(1);
            }
        }
        None => {
            if let Some(file) = cli.file {
                let expand_mode = if cli.expand_1 {
                    Some(ExpandMode::SingleStep)
                } else if cli.expand_full {
                    Some(ExpandMode::Full)
                } else if cli.trace_expand {
                    Some(ExpandMode::Trace)
                } else {
                    None
                };

                if let Some(mode) = expand_mode {
                    return print_expansion_output(&file, mode, cli.macro_boundary_warn);
                }

                let mut env = kernel::checker::Env::new();
                let mut expander = frontend::macro_expander::Expander::new();
                expander.verbose = cli.show_expanded;
                expander.trace_verbose = cli.trace_macros;
                let user_policy = if cli.macro_boundary_warn {
                    MacroBoundaryPolicy::Warn
                } else {
                    MacroBoundaryPolicy::Deny
                };
                if compiler::load_prelude(
                    &mut env,
                    &mut expander,
                    compiler::BackendMode::Dynamic,
                    cli.panic_free,
                    None,
                )
                .is_err()
                {
                    std::process::exit(1);
                }
                expander.set_macro_boundary_policy(user_policy);

                env.set_allow_redefinition(cli.allow_redefine);
                let report = repl::run_file(
                    &file,
                    &mut env,
                    &mut expander,
                    repl::RunFileOptions {
                        verbose: false,
                        panic_free: cli.panic_free,
                        require_axiom_tags: cli.require_axiom_tags,
                        allow_axioms: cli.allow_axioms,
                        prelude_frozen: true,
                        allow_redefine: cli.allow_redefine,
                    },
                );
                if !report.succeeded() {
                    std::process::exit(1);
                }
                return;
            }
            repl::start(
                cli.trace_macros,
                cli.panic_free,
                cli.macro_boundary_warn,
                cli.require_axiom_tags,
                cli.allow_redefine,
                cli.allow_axioms,
            );
        }
    }
}

fn print_expansion_output(path: &str, mode: ExpandMode, macro_boundary_warn: bool) {
    let mut expander = frontend::macro_expander::Expander::new();
    let user_policy = if macro_boundary_warn {
        MacroBoundaryPolicy::Warn
    } else {
        MacroBoundaryPolicy::Deny
    };
    let mut prelude_modules = Vec::new();
    for prelude_path in compiler::prelude_stack_for_backend(compiler::BackendMode::Dynamic) {
        let Ok((filename, content)) = compiler::bundled_layer(prelude_path) else {
            std::process::exit(1);
        };
        let prelude_module = driver::module_id_for_source(filename);
        expander.enter_module(prelude_module.clone());
        expander.set_macro_boundary_policy(MacroBoundaryPolicy::Deny);
        cli::set_prelude_macro_boundary_allowlist(&mut expander, &prelude_module);
        if let Err(err) = load_macros_from_source(&mut expander, content) {
            eprintln!("{}", err);
            std::process::exit(1);
        }
        expander.clear_macro_boundary_allowlist();
        prelude_modules.push(prelude_module);
    }
    expander.set_macro_boundary_policy(user_policy);
    if !prelude_modules.is_empty() {
        expander.set_default_imports(prelude_modules);
    }

    let content = match fs::read_to_string(path) {
        Ok(content) => content,
        Err(e) => {
            eprintln!("Error reading file {}: {:?}", path, e);
            std::process::exit(1);
        }
    };

    match expand_source_with_imports(&content, path, &mut expander, mode) {
        Ok(output) => println!("{}", output),
        Err(err) => {
            eprintln!("{}", err);
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compile_command_defaults_to_auto_backend() {
        let cli = Cli::parse_from(["cli", "compile", "program.lrl"]);
        match cli.command {
            Some(Commands::Compile { backend, .. }) => {
                assert_eq!(backend, compiler::BackendMode::Auto);
            }
            other => panic!("unexpected parsed command: {:?}", other),
        }
    }

    #[test]
    fn compile_mir_command_defaults_to_auto_backend() {
        let cli = Cli::parse_from(["cli", "compile-mir", "program.lrl"]);
        match cli.command {
            Some(Commands::CompileMir { backend, .. }) => {
                assert_eq!(backend, compiler::BackendMode::Auto);
            }
            other => panic!("unexpected parsed command: {:?}", other),
        }
    }

    #[test]
    fn run_command_defaults_to_dynamic_backend() {
        let cli = Cli::parse_from(["cli", "run", "program.lrl"]);
        match cli.command {
            Some(Commands::Run { backend, .. }) => {
                assert_eq!(backend, compiler::BackendMode::Dynamic);
            }
            other => panic!("unexpected parsed command: {:?}", other),
        }
    }

    #[test]
    fn run_command_accepts_typed_backend() {
        let cli = Cli::parse_from(["cli", "run", "program.lrl", "--backend", "typed"]);
        match cli.command {
            Some(Commands::Run { backend, .. }) => {
                assert_eq!(backend, compiler::BackendMode::Typed);
            }
            other => panic!("unexpected parsed command: {:?}", other),
        }
    }
}
