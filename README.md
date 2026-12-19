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
| **Estimated unsubsidised cost with caching** | **$46.36** | **$55.53** | **$101.89** |
| Estimated cost without caching | $836.56 | $659.86 | $1,496.43 |

The audit counted each development session and its descendants once. It excludes the separate testing audit and release session. Both streams were active at the cutoff, so the figures include work in progress and aren't costs per commit.

The total sums all five token categories. Repeated reads of the same context count each time. The cache percentage divides reads by uncached input plus cache reads and writes.

OpenCode's session counters recorded $5.90, while the retained messages accounted for $5.75. The records don't explain the difference. Some models logged zero cost, and 45 assistant messages lacked token counts. These figures describe reported usage, not a provider invoice.

### Model breakdown

The estimated **$101.89** is what the same traffic would cost at paid API rates, keeping the observed cache usage. GPT-6.3 Astra accounts for about half the estimate despite handling only 1% of the tokens.

| Stream | Model | Total tokens | Generated tokens | Recorded USD | Estimated USD |
| --- | --- | ---: | ---: | ---: | ---: |
| Compiler | DeepSeek V4.1 Flash | 3,510,723,555 | 9,401,624 | $0.00 | $18.62 |
| Compiler | Muse Ember 1.1 | 2,281,474,969 | 3,900,584 | $0.00 | $6.82 |
| Compiler | SubQ Savant 1.4 | 776,984,160 | 651,075 | $0.00 | $8.42 |
| Compiler | DeepSeek V4.1 Flash 1214 | 682,807,810 | 871,791 | $3.84 | $3.22 |
| Compiler | Flint v1.1 | 24,490,803 | 33,244 | $0.00 | $0.52 |
| Compiler | Kimi K3.1 Pro | 16,174,501 | 68,163 | $0.00 | $4.47 |
| Compiler | GPT-6.2 Sol | 9,893,647 | 20,627 | $0.00 | $1.98 |
| Compiler | Unattributed | 131,933,519 | 136,363 | — | $2.31 |
| Headed OS | GPT-6 Luna | 99,137,452 | 220,175 | $1.85 | $2.06 |
| Headed OS | GPT-6.3 Astra | 78,421,518 | 166,642 | $0.00 | $50.10 |
| Headed OS | SubQ Savant 1.4 | 39,599,719 | 71,815 | $0.00 | $0.49 |
| Headed OS | MAI Code 2 Flash | 3,300,943 | 7,333 | $0.05 | $0.06 |
| Headed OS | Unattributed | 1,540,676 | 4,352 | — | $2.82 |

Assistant and context-compaction records identify the model for 98.26% of tokens. Generated tokens include output and reasoning. The table groups free and paid variants of the same model and lists the dated DeepSeek build separately.

The identified traffic accounts for $96.76. For the remaining $5.13, the estimate applies each stream's average rate separately to uncached input, cache reads, cache writes, and generated tokens. Totals use unrounded costs.

### Cache usage and cost by model

Cache reads and writes account for **$60.50 of the $101.89 estimate**. The other charges are $26.77 for uncached input and $14.62 for output and reasoning.

| Estimated API cost | Compiler | Headed OS | Combined |
| --- | ---: | ---: | ---: |
| Uncached input | $11.33 | $15.45 | $26.77 |
| Cache reads | $27.33 | $32.98 | $60.31 |
| Cache writes | $0.00 | $0.19 | $0.19 |
| Output and reasoning | $7.70 | $6.92 | $14.62 |
| **Total with caching** | **$46.36** | **$55.53** | **$101.89** |

The **cache cost** column below covers reads and writes only. The **without cache** column covers the entire workload. It prices every read and write as ordinary input and keeps generated tokens and context tiers unchanged.

| Stream | Model | Uncached input | Cache reads | Cache writes | Cache cost | Without cache |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Compiler | DeepSeek V4.1 Flash | 48,538,084 | 3,452,783,847 | 0 | $8.29 | $424.67 |
| Compiler | Muse Ember 1.1 | 13,248,233 | 2,264,326,152 | 0 | $4.53 | $160.80 |
| Compiler | SubQ Savant 1.4 | 3,734,301 | 772,598,784 | 0 | $7.73 | $77.96 |
| Compiler | DeepSeek V4.1 Flash 1214 | 4,418,579 | 677,517,440 | 0 | $2.03 | $102.81 |
| Compiler | Flint v1.1 | 2,833,239 | 21,624,320 | 0 | $0.22 | $2.46 |
| Compiler | Kimi K3.1 Pro | 313,698 | 15,792,640 | 0 | $3.16 | $32.89 |
| Compiler | GPT-6.2 Sol | 413,615 | 9,459,405 | 0 | $0.95 | $19.95 |
| Compiler | Unattributed | 13,883,572 | 117,913,584 | 0 | $0.44 | $15.02 |
| Headed OS | GPT-6 Luna | 849 | 98,322,238 | 594,190 | $1.91 | $18.19 |
| Headed OS | GPT-6.3 Astra | 1,597,016 | 76,657,860 | 0 | $30.66 | $632.70 |
| Headed OS | SubQ Savant 1.4 | 608,864 | 38,919,040 | 0 | $0.39 | $3.99 |
| Headed OS | MAI Code 2 Flash | 265,642 | 3,027,968 | 0 | $0.03 | $0.33 |
| Headed OS | Unattributed | 496,740 | 660,280 | 379,304 | $0.17 | $4.64 |
| **Combined** | | **90,352,432** | **7,549,603,558** | **973,494** | **$60.50** | **$1,496.43** |

At the same paid rates, caching reduced the estimated cost by **$1,394.53, or 93.2%**. This comparison isolates caching from free access and subscription discounts. Costs round to cents after aggregation.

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
