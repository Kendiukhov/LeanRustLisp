# Build Instructions

## Requirements
- Rust (latest stable).

## Commands

```bash
cargo build --locked --release
cargo test --locked --workspace
cargo run -p cli -- check tests/hello.lrl
cargo run -p cli -- run tests/hello.lrl
```

Cargo uses the workspace `target/` directory by default. Set `CARGO_TARGET_DIR` in your shell if you prefer a different disk. The CLI embeds the default prelude at build time.

## macOS linker troubleshooting

If `ld` reports an unknown `arm64e.x1` architecture in the macOS 27 SDK's `libSystem.tbd`, the installed linker cannot read that SDK. Use a matching toolchain or select a compatible installed SDK in the current terminal. On a machine with the 26.5 Command Line Tools SDK, the following also applies to the compiler invoked by `run` and `compile`.

```bash
export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk
```

## Environment Variables
- `LRL_DEFEQ_FUEL`: Control kernel fuel.
- `RUST_LOG`: Enable logging (if env_logger is configured).
