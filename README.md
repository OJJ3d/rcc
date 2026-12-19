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
#include <stddef.h>

extern int puts(const char *);

int main(void) {
	const char *message = "Hello from rcc!";
	return message == NULL || puts(message) < 0;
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

The [comparison suite](scripts/test_wsl.sh) compiles C programs with rcc and GCC and compares their exit codes. It also checks optimized builds, preprocessing, and assembly output. Each run prints the location of its results and compiler logs. If the host cannot execute 32-bit programs, the suite reports that subset as skipped.

## Build a release archive

On x86-64 Linux, install Rust through rustup and make sure `readelf` is available. Run the following from the repository root:

```sh
rustup component add rust-docs
rustup target add x86_64-unknown-linux-musl
bash scripts/package_linux.sh
```

The script reads the version from `Cargo.toml` and writes the archive and `SHA256SUMS` to `dist/rcc-<version>-linux-x86_64/`. You can pass another output parent directory. The archive contains a statically linked compiler, bundled C headers, the [rcc MIT license](LICENSE), and Rust runtime notices. The `rcc` executable does not use the host's glibc. The first-program example still needs GCC for linking.

Extract the archive and repeat the first-program example with the extracted binary. To run the GCC comparison and ELF visibility checks against that binary, pass its path to `bash scripts/test_wsl.sh "$RCC"` and `bash desktop/check-visibility "$RCC"`.

## Release candidate validation

The [v0.1.1 release candidate](RELEASE_NOTES.md) was tested on x86-64 Linux under WSL on December 19, 2026. The GitHub download linked above is v0.1.0.

| Check | Result |
| --- | ---: |
| Rust unit tests | 150/150 |
| Compiler regression tests | 11/11 |
| GCC comparison: execution | 48/48 |
| GCC comparison: compile only | 144/144 |
| GCC comparison: execution across optimization levels | 144/144 |
| Preprocessing and assembly output | 48/48 |
| 32-bit execution | 13/13 |
| ELF symbol visibility and relocations | 3/3 targets |
| Archive checksum, extraction, and first-program example | Passed |

The 397 comparison checks passed against both the source build and the extracted release binary. The ELF checks used the packaged compiler to produce objects for x86-64, AArch64, and RISC-V 64.

## Linux desktop boot results

The `headed-os` branch was merged into `main` in [`10fae1b`](https://github.com/OJJ3d/rcc/commit/10fae1b). On December 19, 2026, all three QEMU guests booted Linux 6.9 and opened a BusyBox shell in `xterm`. A command typed into each graphical terminal printed the guest architecture and terminal device. The same output appeared in the serial logs:

```text
RCC_TERMINAL_OK x86_64 /dev/pts/0
RCC_TERMINAL_OK aarch64 /dev/pts/0
RCC_TERMINAL_OK riscv64 /dev/pts/0
```

Screenshots: [x86-64](docs/boot-validation/amd64.png), [AArch64](docs/boot-validation/arm64.png), and [RISC-V 64](docs/boot-validation/riscv64.png).

The kernel and initramfs checksums matched for all three guests. The boot test used existing images. It did not rebuild the kernels with the v0.1.1 compiler. See the [desktop guide](desktop/README.md) for the local files and QEMU setup.

<details>
<summary>Historical validation and development statistics</summary>

## Validation and benchmarks

These results come from rcc at commit `126cf23` on 2026-12-19. The host was x86-64 Linux under WSL on an AMD Ryzen 9 8940HX, with Rust 1.100.1 and GCC 15.2.0.

### Repository tests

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

The 397 comparison checks reuse C programs across modes. The compiler passed the visibility checks for x86-64, AArch64, and RISC-V 64.

### GCC C torture

The [GCC 17 C torture suite](https://gcc.gnu.org/onlinedocs/gccint/c-torture.html) at `b450cd3fd` ran with rcc at `-O0` and `-O2` across the execute, compile, ieee, and builtins groups. A pass means the case compiled, linked, and exited 0 within the limits.

| Category | Count |
| --- | ---: |
| pass | 7,557 |
| build-error | 103 |
| nonzero exit | 50 |
| timeout | 4 |
| Total | 7,714 |

The suite has 3,857 test files. Each file runs twice, once per optimization level, for 7,714 jobs. The harness skips cases that require unsupported target features or flags such as `-m32`, `-fwrapv`, or `-march`, and applies a 90 s compile limit and a 10 s run limit.

### SQLite

| Check | Result |
| --- | --- |
| SQLite 3.46.1 amalgamation compiled by rcc | pass |
| Driver smoke test: open, create, insert, select | pass, 2 rows returned |
| TCL veryquick suite (testfixture built by rcc) | 0 errors out of 318,400 tests |

The driver test links `sqlite3.c` compiled with `rcc -O2` against a small C driver. It prints `libversion=3.46.1` and the rows `id=1;name=alice;val=1.5` and `id=2;name=bob;val=2.25`.

The veryquick suite used SQLite 3.45.3 test sources. The test harness, `tclsqlite.c`, and the SQLite core were compiled by rcc into `testfixture`, which ran `test/veryquick.test` on 2026-12-19.

### SQLite speed benchmark

The benchmark compiles the SQLite 3.46.0 amalgamation with each compiler at `-O0` and `-O2`. It then runs the same SQL workload in both binaries, with a 100,000-row table, aggregates, sorts, indexes, joins, updates, and deletes. Elapsed time is wall clock for one run each.

| Binary | -O0 elapsed | -O2 elapsed | -O0 peak RSS | -O2 peak RSS | -O0 size | -O2 size |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GCC 15.2.0 | 1.69 s | 0.43 s | 7.9 MB | 7.6 MB | 1,668,160 bytes | 1,448,096 bytes |
| rcc | 3.56 s | 1.84 s | 13.8 MB | 9.2 MB | 8,476,200 bytes | 2,756,304 bytes |

Both compilers passed all 5 crash tests that the benchmark script defines, with no crashed binary. Both runs used the same machine and session. The figures are one run per binary and optimization level, so they are a ballpark, not a tuned comparison.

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
| **Estimated unsubsidised cost with caching** | **$46.36** | **$55.53** | **$101.89** |

The audit counted each development session and its descendants once. It excludes the separate testing audit and release session. Both streams were active at the cutoff, so the figures include work in progress and aren't costs per commit.

The total sums all five token categories. Repeated reads of the same context count each time. The cache percentage divides reads by uncached input plus cache reads and writes.

OpenCode's session counters recorded $5.90, while the retained messages accounted for $5.75. The records don't explain the difference. Some models logged zero cost, and 45 assistant messages lacked token counts. These figures describe reported usage, not a provider invoice.

### Model breakdown

The **$101.89** estimate at paid API rates includes **$60.50** for cache reads and writes. Each model's estimated total already includes its cache cost. All prices are in USD.

| Stream | Model | Total tokens | Cache reads | Cache writes | Generated tokens | Recorded | Est. cache cost | Est. total |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Compiler | DeepSeek V4.1 Flash | 3,510,723,555 | 3,452,783,847 | 0 | 9,401,624 | $0.00 | $8.29 | $18.62 |
| Compiler | Muse Ember 1.1 | 2,281,474,969 | 2,264,326,152 | 0 | 3,900,584 | $0.00 | $4.53 | $6.82 |
| Compiler | SubQ Savant 1.4 | 776,984,160 | 772,598,784 | 0 | 651,075 | $0.00 | $7.73 | $8.42 |
| Compiler | DeepSeek V4.1 Flash 1214 | 682,807,810 | 677,517,440 | 0 | 871,791 | $3.84 | $2.03 | $3.22 |
| Compiler | Flint v1.1 | 24,490,803 | 21,624,320 | 0 | 33,244 | $0.00 | $0.22 | $0.52 |
| Compiler | Kimi K3.1 Pro | 16,174,501 | 15,792,640 | 0 | 68,163 | $0.00 | $3.16 | $4.47 |
| Compiler | GPT-6.2 Sol | 9,893,647 | 9,459,405 | 0 | 20,627 | $0.00 | $0.95 | $1.98 |
| Compiler | Unattributed | 131,933,519 | 117,913,584 | 0 | 136,363 | — | $0.44 | $2.31 |
| Headed OS | GPT-6 Luna | 99,137,452 | 98,322,238 | 594,190 | 220,175 | $1.85 | $1.91 | $2.06 |
| Headed OS | GPT-6.3 Astra | 78,421,518 | 76,657,860 | 0 | 166,642 | $0.00 | $30.66 | $50.10 |
| Headed OS | SubQ Savant 1.4 | 39,599,719 | 38,919,040 | 0 | 71,815 | $0.00 | $0.39 | $0.49 |
| Headed OS | MAI Code 2 Flash | 3,300,943 | 3,027,968 | 0 | 7,333 | $0.05 | $0.03 | $0.06 |
| Headed OS | Unattributed | 1,540,676 | 660,280 | 379,304 | 4,352 | — | $0.17 | $2.82 |

Assistant and context-compaction records identify the model for 98.26% of tokens. Generated tokens include output and reasoning. The table groups free and paid variants of the same model and lists the dated DeepSeek build separately.

The identified traffic accounts for $96.76. For the remaining $5.13, the estimate applies each stream's average rate separately to uncached input, cache reads, cache writes, and generated tokens. Totals use unrounded costs.

<details>
<summary>Pricing assumptions and rates per million tokens</summary>

Rates come from the [Models.dev catalogue](https://models.dev/api.json) on December 19, 2026. The calculation multiplies each message's token counts by the corresponding USD rates. It prices reasoning at the output rate and excludes subscription fees. Flint had no paid listing, so its estimate uses SubQ Savant's rates as a proxy.

| Model | Rate source | Input | Cache read | Cache write | Output |
| --- | --- | ---: | ---: | ---: | ---: |
| DeepSeek V4.1 Flash | OpenCode | 0.12 | 0.0024 | — | 0.48 |
| DeepSeek V4.1 Flash 1214 | OpenRouter | 0.15 | 0.003 | — | 0.60 |
| Muse Ember 1.1 | Meta | 0.07 | 0.002 | — | 0.35 |
| SubQ Savant 1.4 | SubQ | 0.10 | 0.01 | — | 0.50 |
| Kimi K3.1 Pro | Moonshot AI | 2 | 0.20 | 2 | 10 |
| GPT-6.2 Sol | OpenAI | 2 | 0.10 | 2.50 | 10 |
| GPT-6.3 Astra | OpenAI | 8 | 0.40 | 10 | 40 |
| GPT-6 Luna | OpenAI | 0.10 | 0.01 | 0.125 | 0.50 |
| GPT-6 Luna above 272,000 input tokens | OpenAI | 0.20 | 0.02 | 0.25 | 0.75 |
| MAI Code 2 Flash | GitHub Copilot | 0.10 | 0.01 | — | 0.50 |

The higher Luna rate applied to 192 messages, counting cached input toward the threshold. No Sol or Astra messages crossed it. A dash in the rate table means no cache writes needed pricing.

</details>

</details>
