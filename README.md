# rcc

rcc is a C compiler written in Rust. It preprocesses C, optimizes an intermediate representation, and emits assembly or ELF object files for Linux. The compiler uses the Rust standard library with no third-party crates.

The [v0.1.0 release](https://github.com/OJJ3d/rcc/releases/tag/v0.1.0) includes a Linux x86-64 binary and C headers. The compiler also has backends for 32-bit x86, AArch64, and 64-bit RISC-V.

## Compile your first program

Use an x86-64 Linux shell or WSL. You'll need GCC for the final link.

If you downloaded the release, run these commands in the download directory. Keep `bin/` and `include/` together so rcc can find its headers.

```sh
sha256sum -c SHA256SUMS
tar -xzf rcc-0.1.0-linux-x86_64.tar.gz
RCC="$PWD/rcc-0.1.0-linux-x86_64/bin/rcc"
```

To build from source instead, install the stable Rust toolchain and run these commands from the repository root:

```sh
cargo build --release --locked
RCC="$PWD/target/release/rcc"
```

In the same shell, compile a C file with rcc and link it with GCC:

```sh
cat > hello.c <<'EOF'
extern int puts(const char *);

int main(void) {
	puts("Hello from rcc!");
	return 0;
}
EOF

"$RCC" -O2 -c hello.c -o hello.o
gcc -no-pie hello.o -o hello
./hello
```

You should see `Hello from rcc!`.

## Inspect the compiler output

| Command | Result |
| --- | --- |
| `"$RCC" -E hello.c` | Print the preprocessed C source. |
| `"$RCC" -S hello.c -o hello.s` | Write assembly to `hello.s`. |
| `"$RCC" -dumpmachine` | Print the target triple. |

`rcc --version` reports `14.2.0` for GCC compatibility. Check [Cargo.toml](Cargo.toml) for the rcc package version.

## Run the tests

From the repository root, run the Rust tests and the Linux comparison suite:

```sh
cargo test --locked
bash scripts/test_wsl.sh
```

The [comparison suite](scripts/test_wsl.sh) compiles C programs with rcc and GCC and compares their exit codes. It also checks optimized builds, preprocessing, and assembly output. See `/tmp/rcc-tests/results.txt` for individual results.

## Linux desktop experiment

The [headed-os branch](https://github.com/OJJ3d/rcc/tree/headed-os) contains compiler changes and scripts for booting Linux desktops under QEMU on x86-64, ARM64, and RISC-V. The scripts depend on local kernel trees and guest filesystems that aren't in the repository. See the [desktop guide](https://github.com/OJJ3d/rcc/blob/headed-os/desktop/README.md) for the build and boot workflow.
