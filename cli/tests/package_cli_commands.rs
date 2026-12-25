use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("cli crate must be inside workspace root")
        .to_path_buf()
}

fn unique_temp_dir(prefix: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time should be after unix epoch")
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "lrl_package_cli_{}_{}_{}",
        prefix,
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&path).expect("failed to create temp directory");
    path
}

fn copy_dir_recursive(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("failed to create destination fixture directory");
    let mut entries: Vec<PathBuf> = fs::read_dir(from)
        .expect("failed to read fixture source directory")
        .filter_map(|entry| entry.ok().map(|item| item.path()))
        .collect();
    entries.sort();

    for entry in entries {
        let name = entry
            .file_name()
            .expect("fixture entry should have a file name");
        if name.to_string_lossy().starts_with("._") {
            continue;
        }
        let target = to.join(name);
        if entry.is_dir() {
            copy_dir_recursive(&entry, &target);
        } else {
            fs::copy(&entry, &target).expect("failed to copy fixture file");
        }
    }
}

fn copy_fixture(relative: &str, test_name: &str) -> PathBuf {
    let source = workspace_root().join(relative);
    let target = unique_temp_dir(test_name);
    copy_dir_recursive(&source, &target);
    target
}

fn run_cli(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cli"))
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("failed to run cli binary")
}

fn assert_success(output: &Output, context: &str) {
    assert!(
        output.status.success(),
        "{} failed\nstdout:\n{}\nstderr:\n{}",
        context,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn package_cli_build_run_and_clean_commands_work() {
    let fixture = copy_fixture("tests/packages/simple_workspace", "simple_workspace_cli");

    let build_output = run_cli(&fixture, &["build"]);
    assert_success(&build_output, "cli build");
    assert!(
        fixture.join("lrl.lock").exists(),
        "build command should generate lockfile"
    );

    let locked_output = run_cli(&fixture, &["build", "--locked"]);
    assert_success(&locked_output, "cli build --locked");

    let run_output = run_cli(&fixture, &["run", "app"]);
    assert_success(&run_output, "cli run app");

    let clean_output = run_cli(&fixture, &["clean"]);
    assert_success(&clean_output, "cli clean");
    assert!(
        !fixture.join("build/lrl").exists(),
        "clean command should remove build/lrl directory"
    );
}

#[test]
fn package_cli_new_command_scaffolds_manifest_and_source() {
    let root = unique_temp_dir("new_command");
    let output = run_cli(&root, &["new", "demo_pkg"]);
    assert_success(&output, "cli new demo_pkg");

    let package_root = root.join("demo_pkg");
    assert!(
        package_root.join("lrl.toml").exists(),
        "new command should create lrl.toml"
    );
    assert!(
        package_root.join("src/main.lrl").exists(),
        "new command should create src/main.lrl"
    );
}

#[test]
fn package_cli_new_preserves_existing_source_without_a_manifest() {
    let root = unique_temp_dir("existing_source");
    let package = root.join("demo_pkg");
    fs::create_dir_all(package.join("src")).unwrap();
    let source = package.join("src/main.lrl");
    let original = "(def main Nat 42)\n";
    fs::write(&source, original).unwrap();

    let output = run_cli(&root, &["new", "demo_pkg"]);
    assert_eq!(fs::read_to_string(&source).unwrap(), original);
    assert!(!package.join("lrl.toml").exists());
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("main.lrl"));
}

#[test]
fn file_runs_use_the_bundled_prelude_and_explicit_main() {
    // No checkout or stdlib in the working directory. Appending a helper or a
    // type declaration must not change the entry point, even inside a module.
    let root = unique_temp_dir("portable_run");
    let source = r#"
        (module Demo)
        (def Library.main Nat 3)
        (def entry Nat 4)
        (def main Text (print "Hi"))
        (def helper Nat 7)
        (inductive Tail (sort 1) (ctor tail Tail))
    "#;
    fs::write(root.join("demo.lrl"), source).unwrap();
    for args in [
        &["run", "demo.lrl"][..],
        &["run", "demo.lrl", "--backend", "typed"],
    ] {
        let run = run_cli(&root, args);
        assert_success(&run, "run main outside the checkout");
        let text = String::from_utf8_lossy(&run.stdout);
        assert_eq!(text.lines().collect::<Vec<_>>(), ["Hi", "Result: Hi"]);
        assert!(run.stderr.is_empty(), "unexpected build noise during run");
    }

    let checked = run_cli(&root, &["check", "demo.lrl"]);
    assert_success(&checked, "check without execution");
    assert!(!String::from_utf8_lossy(&checked.stdout)
        .lines()
        .any(|line| line == "Hi"));
    fs::write(root.join("demo.lrl"), "(def main Nat false)").unwrap();
    assert!(!run_cli(&root, &["check", "demo.lrl"]).status.success());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn runtime_operations_do_not_prove_placeholder_equations() {
    let root = unique_temp_dir("primitive_reduction");
    // Run in the workspace so this test isolates definitional equality from
    // the separate issue of finding the prelude outside the checkout.
    let file = root.join("laws.lrl");
    fs::write(
        &file,
        r#"
        (def float_law (pi a Float (pi b Float (Eq Float (+f a b) a)))
          (lam a Float (lam b Float (refl Float a))))
        (def file_law (pi p Text (Eq Text (read_file p) p))
          (lam p Text (refl Text p)))
        (def print_law (pi n Nat (Eq Nat (print_nat n) n))
          (lam n Nat (refl Nat n)))
    "#,
    )
    .unwrap();
    let output = run_cli(&workspace_root(), &["run", file.to_str().unwrap()]);
    let diagnostics = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success(), "accepted placeholder equations");
    for name in ["float_law", "file_law", "print_law"] {
        assert!(
            diagnostics
                .lines()
                .any(|line| line.contains("F0214") && line.contains(name)),
            "expected a type mismatch for {name}: {diagnostics}"
        );
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn interactive_display_does_not_evaluate_runtime_placeholders() {
    let root = unique_temp_dir("opaque_display");
    fs::write(root.join("display.lrl"), "(read_file \"x\")").unwrap();
    let display = run_cli(&root, &["display.lrl"]);
    assert_success(&display, "display opaque call");
    let stdout = String::from_utf8_lossy(&display.stdout);
    assert!(
        stdout
            .lines()
            .any(|line| line.starts_with("Eval:") && line.contains("read_file")),
        "the file name must not be shown as the file contents: {stdout}"
    );
    let checked = run_cli(&root, &["check", "display.lrl"]);
    assert_success(&checked, "check top-level expression");
    assert!(!String::from_utf8_lossy(&checked.stdout).contains("Eval:"));
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn legacy_entry_and_declaration_only_files_still_work() {
    let root = unique_temp_dir("legacy_entry");
    let file = root.join("legacy.lrl");
    fs::write(&file, "(def entry Nat 42) (def helper Nat 7)").unwrap();
    let run = run_cli(&root, &["run", "legacy.lrl"]);
    assert_success(&run, "legacy entry");
    assert!(String::from_utf8_lossy(&run.stdout).contains("Result: Nat(42)"));

    fs::write(
        &file,
        "(def helper Nat 42) (inductive Tail (sort 1) (ctor tail Tail))",
    )
    .unwrap();
    let declarations = run_cli(&root, &["run", "legacy.lrl"]);
    assert_success(&declarations, "declaration-only file");
    assert!(!String::from_utf8_lossy(&declarations.stdout).contains("Result:"));
    let compiled = run_cli(
        &root,
        &[
            "compile",
            "legacy.lrl",
            "--backend",
            "typed",
            "-o",
            "fallback",
        ],
    );
    assert_success(&compiled, "last ordinary definition fallback");
    let binary = Command::new(root.join("fallback")).output().unwrap();
    assert_success(&binary, "fallback program");
    assert_eq!(String::from_utf8_lossy(&binary.stdout).trim(), "Result: 42");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn bundled_layers_do_not_shadow_project_macro_imports() {
    let root = unique_temp_dir("bundled_module_ids");
    fs::create_dir(root.join("stdlib")).unwrap();
    fs::write(
        root.join("stdlib/prelude_api.lrl"),
        "(defmacro project-constant (name) (def name Nat 42))",
    )
    .unwrap();
    fs::write(
        root.join("main.lrl"),
        r#"(import-macros "stdlib/prelude_api.lrl") (project-constant value) (def main Nat value)"#,
    )
    .unwrap();
    let checked = run_cli(&root, &["check", "main.lrl"]);
    assert_success(
        &checked,
        "import project macros with the same path as an embedded layer",
    );
    fs::remove_dir_all(root).unwrap();
}
