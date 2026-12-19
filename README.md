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

The [desktop guide](desktop/README.md) explains how to boot Linux desktops under QEMU on x86-64, ARM64, and RISC-V. The scripts depend on local kernel trees and guest filesystems that aren't in the repository.

## Project statistics

### Merge validation

These results cover the merge of `main` at `207404d` and `headed-os` at `4d308fc` on December 19, 2026. The host was x86-64 Linux under WSL.

| Check | Result |
| --- | ---: |
| Rust unit tests | 150/150 |
| Compiler regression tests | 11/11 |
| GCC comparison: execution | 48/48 |
| Compile only | 144/144 |
| Optimized execution | 144/144 |
| Preprocessing and assembly | 48/48 |
| 32-bit execution | 13/13 |
| Symbol visibility and relocations | 3/3 targets |
| QEMU desktop boots | 3/3 guests |

The 397 comparison checks reuse C programs across modes. The merged compiler passed the [visibility checks](desktop/check-visibility) for x86-64, AArch64, and RISC-V 64. It also passed the x86-64 register, loop, and GS segment examples.

The [boot tests](desktop/test-boot) used existing kernels and guest images on all three architectures. They checked the clock, HTTPS, VNC, JWM, xterm, and xclock. They did not rebuild the kernels with the merged compiler or test interactive input.

### Development tokens and cost

OpenCode session counters as of December 19, 2026, at 15:05:30 UTC:

| Metric | Compiler | Headed OS | Combined |
| --- | ---: | ---: | ---: |
| Sessions including subagents | 65 | 2 | 67 |
| Uncached input tokens | 87,383,321 | 2,969,111 | 90,352,432 |
| Cache reads | 7,332,016,172 | 217,587,386 | 7,549,603,558 |
| Cache writes | 0 | 973,494 | 973,494 |
| Output tokens | 5,711,448 | 258,045 | 5,969,493 |
| Reasoning tokens | 9,372,023 | 212,272 | 9,584,295 |
| **Total tokens including cache traffic** | **7,434,482,964** | **222,000,308** | **7,656,483,272** |
| Cache reads as a share of input | 98.82% | 98.22% | 98.80% |
| **Recorded cost in USD** | **$3.89** | **$2.01** | **$5.90** |

The audit counted each development session and its descendants once. It excludes the separate testing audit and release session. Both streams were active at the cutoff, so the figures include work in progress and aren't costs per commit.

The total sums all five token categories. Repeated reads of the same context count each time. The cache percentage divides reads by uncached input plus cache reads and writes.

OpenCode's session counters recorded $5.90, while the retained messages accounted for $5.75. The records don't explain the difference. Some models logged zero cost, and 45 assistant messages lacked token counts. These figures describe reported usage, not a provider invoice.
