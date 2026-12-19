# rcc

rcc is a C compiler and ELF linker written in Rust, with no third-party Rust dependencies. It targets x86, x86-64, AArch64, and RISC-V 64, emits DWARF debug information, and compiles Linux x86 real-mode C code with `-m16`.

| [Linux 6.9](#linux-desktop-boot-results) | [27,836 bytes](docs/boot-validation/linux-build.md) | [97.96%](docs/validation/gcc-torture.md) | [318,400](docs/validation/applications.md) | [0](Cargo.lock) |
| --- | --- | --- | --- | --- |
| Desktop on 3 targets | Native x86 setup | GCC torture jobs passed | SQLite tests without errors | Third-party Rust crates |

[Download v0.1.1](https://github.com/OJJ3d/rcc/releases/tag/v0.1.1) · [Compile and link without GCC](#compile-and-link-with-rcc-alone)

![Linux 6.9 on x86-64, showing a BusyBox shell responding to a VNC keyboard challenge](docs/boot-validation/amd64-input.png)

## Linux desktop boot results

Linux 6.9 booted into a JWM desktop with `xterm`, BusyBox, and `xclock` on three architectures. To test keyboard input, the host generated a random challenge **after boot**, clicked the terminal, typed a command over VNC, and pressed Enter. The test passed only after the guest returned the exact challenge, the architecture reported by `uname -m`, and the terminal reported by `tty`. The response appeared in both `xterm` and the serial console.

| Guest | Shell response to VNC keyboard input | Screenshot |
| --- | --- | --- |
| x86-64 | `RCC_INPUT_OK 814aa9c72781 x86_64 /dev/pts/0` | [x86-64](docs/boot-validation/amd64-input.png) |
| AArch64 | `RCC_INPUT_OK 49ffd0024996 aarch64 /dev/pts/0` | [AArch64](docs/boot-validation/arm64-input.png) |
| RISC-V 64 | `RCC_INPUT_OK a3f3d299861f riscv64 /dev/pts/0` | [RISC-V 64](docs/boot-validation/riscv64-input.png) |

[Timestamped transcript of the VNC input and guest serial responses](docs/boot-validation/terminal-input.txt).

These interactive tests used stock QEMU and checksum-verified kernel and initramfs images. In a separate x86-64 replay, rcc rebuilt 20 Linux setup C files with `-m16`. The 27,836-byte setup stage booted Linux and started `xterm` when combined with the existing kernel payload and assembly objects. See the [build scope, config, and boot transcript](docs/boot-validation/linux-build.md).

### QEMU guest tests

**Networking.** From inside each guest, [`desktop/check-network`](desktop/check-network) requested `https://example.com/` and checked for `Example Domain` in the response body. All three guests returned HTTP 200 with certificate verification result `0` and emitted `NETWORK_OK`. See the [serial results](docs/validation/evidence/networking.txt).

**Persistent storage.** Separate disk-backed guests mounted an ext4 volume, wrote a payload and downloaded packages, and stored their SHA-256 hashes in a manifest on that volume. After reboot, the readback test mounted the disk and checked the same manifest with `sha256sum -c` before emitting `PERSISTENCE_OK`. All three guests passed. See the [before-and-after checks and disk manifests](docs/validation/evidence/persistence.txt) and the [guest check script](desktop/exercise). The graphical desktop boot by itself does not test persistence.

The disk-backed guests also ran package and file-transfer checks for about five minutes each:

| Guest | Completed disk test rounds | Disk data survived reboot | Separate cold-boot series |
| --- | ---: | --- | ---: |
| x86-64 | 28 | Yes | 6/6 |
| AArch64 | 22 | Yes | 9/10 |
| RISC-V 64 | 23 | Yes | 6/6 |

The AArch64 cold-boot series recorded one kernel fault. A separate AArch64 disk run also recorded a fault, and an earlier RISC-V attempt stopped at firmware. See the [complete guest test summary](docs/validation/evidence/guest-tests.tsv) and the [desktop guide](desktop/README.md) for the local kernel and guest files needed to run the experiment. These images are not part of the release archive.

## Verified capabilities

| Achievement | Evidence |
| --- | --- |
| Linux 6.9 built from source on AArch64 and RISC-V 64; native x86 setup compiled | [Full kernel build logs, configs, compiler commits, and boot outcomes](docs/boot-validation/linux-build.md) |
| Graphical terminal on three architectures | [Interactive output and screenshots](#linux-desktop-boot-results) |
| Guest networking and persistent disk files | [HTTPS logs](docs/validation/evidence/networking.txt), [post-reboot checksum checks](docs/validation/evidence/persistence.txt), [validation scripts](desktop/validate) |
| Integrated ELF linker | [Implementation, linker tests, and runnable static ELF smoke test](docs/validation/toolchain.md#elf-linking) |
| DWARF debugging | [Emitter, readelf output, and GDB source breakpoint](docs/validation/toolchain.md#dwarf-debugging) |
| Zero third-party Rust crates | [Cargo.lock](Cargo.lock) |

## Real-world software validation

| Application | Result | Evidence |
| --- | --- | --- |
| SQLite 3.45.3 | **0 errors out of 318,400 tests** in Tcl `veryquick` | [Run notes](docs/validation/applications.md), [complete test output](docs/validation/evidence/sqlite-veryquick.log.gz) |
| PostgreSQL 16.4 | **216/216** core SQL regression tests passed in the local build | [Compiler metadata and test output](docs/validation/evidence/postgresql-16.4.txt) |
| FFmpeg 6.1 | Encoded and decoded five FFV1 frames. The rcc FATE run logged 1,478 distinct tests and 12 explicit failures. | [Build options, smoke result, failures, and GCC control](docs/validation/evidence/ffmpeg-6.1.txt) |
| QEMU 9.0.0 | rcc built the x86-64, AArch64, and RISC-V 64 emulators. All three initialized a paused machine, answered QMP, and quit. | [Build and startup results](docs/validation/evidence/qemu-9.0.0-build.txt) |

These results come from several local compiler builds. The rcc-built QEMU check verifies startup and monitor commands. The desktop, networking, and disk test results in this README come from separate guest runs.

## Correctness and benchmarks

- **GCC C torture:** 7,557 of 7,714 jobs passed at `-O0` and `-O2`. The [complete results and replay harness](docs/validation/gcc-torture.md) record selection rules, timeouts, and failures.
- **v0.1.1:** 150 unit tests, 11 compiler regressions, and 397 GCC comparison checks passed. The extracted binary built both quick-start examples and passed ELF visibility checks for x86-64, AArch64, and RISC-V 64. See the [release notes](RELEASE_NOTES.md).
- **SQLite workload:** the SQLite 3.46.1 amalgamation built with rcc and passed an open, create, insert, and select smoke test. In a separate single-run SQLite 3.46.0 benchmark, the `-O2` workload took 1.84 s with rcc and 0.43 s with GCC on the same host. See the [workload and full comparison](docs/validation/benchmarks.md).

## Comparison with Claude's C Compiler

Both compilers are written in Rust and target four architectures. The clearest difference in the published Linux demonstrations is the x86 setup stage: rcc compiled the [real-mode C code with `-m16`](docs/boot-validation/linux-build.md), while [Anthropic reports using GCC for this stage](https://www.anthropic.com/engineering/building-c-compiler#evaluation).

See the [capability comparison](docs/comparison-ccc.md) for the linker, DWARF, Linux, guest validation, and links to CCC's pinned source and build instructions.

## Development expenditure

| rcc recorded through the release audit | rcc historical paid-rate estimate | CCC reported API spend |
| ---: | ---: | ---: |
| [$5.90](docs/development-cost.md#release-audit) | [$101.89](docs/development-cost.md#original-audit) | [About $20,000](https://www.anthropic.com/engineering/building-c-compiler#evaluation) |

The refreshed audit includes the newer validation work and counts **7.84 billion tokens including cache traffic**, up from 7.66 billion. Recorded spend still rounds to $5.90 because the later validation and release sessions recorded $0.00. That is a telemetry total, not an invoice or a claim that the newer work was free. The $101.89 estimate still applies only to the original snapshot.

## Quick start

On x86-64 Linux or WSL, download the [v0.1.1 archive and `SHA256SUMS`](https://github.com/OJJ3d/rcc/releases/tag/v0.1.1). Keep `bin/` and `include/` together after extracting:

```sh
sha256sum -c SHA256SUMS
tar -xzf rcc-0.1.1-linux-x86_64.tar.gz
RCC="$PWD/rcc-0.1.1-linux-x86_64/bin/rcc"
```

To build from source with stable Rust instead:

```sh
cargo build --release --locked
RCC="$PWD/target/release/rcc"
```

### Compile and link with rcc alone

This x86-64 Linux example supplies its own `_start` and uses Linux syscalls instead of libc. rcc compiles the C source and links a static executable without GCC or an external linker.

```sh
cat > native.c <<'EOF'
void _start(void) {
	static const char message[] = "Hello from rcc's linker!\n";
	__asm__ volatile("syscall"
		: : "a"(1L), "D"(1L), "S"(message), "d"(sizeof message - 1)
		: "rcx", "r11", "memory");
	__asm__ volatile("syscall"
		: : "a"(60L), "D"(0L) : "rcx", "r11", "memory");
	__builtin_unreachable();
}
EOF

"$RCC" -nostdlib -static -no-pie native.c -o native
./native
```

### Compile with rcc and link with libc

Use GCC as the link driver to supply the system startup code and libc:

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

The program prints `Hello from rcc!`. Use `"$RCC" -E hello.c` to inspect preprocessed output, `"$RCC" -S hello.c` for assembly, or `"$RCC" -dumpmachine` for the target. `rcc --version` reports `14.2.0` for GCC compatibility. The package version is in [Cargo.toml](Cargo.toml).

### Run the tests

```sh
cargo test --locked
bash scripts/test_wsl.sh
```

The comparison script prints the results and log paths. Pass an extracted rcc executable as an argument to test an archive build. The script skips its 32-bit execution checks on hosts that cannot run them.

### Build a release archive

On x86-64 Linux, install Rust via rustup and make `readelf` available:

```sh
rustup component add rust-docs
rustup target add x86_64-unknown-linux-musl
bash scripts/package_linux.sh
```

The script writes a statically linked compiler, bundled headers, license notices, and `SHA256SUMS` under `dist/`. See the [v0.1.1 release notes](RELEASE_NOTES.md).

## Architecture and limitations

See [compiler architecture](docs/architecture.md) for the path from C to ELF and [known limits](docs/limitations.md) for what the tests do not cover.

### Exactly where GCC is used

| Build or test | GCC's role |
| --- | --- |
| [Linux x86 real-mode replay](docs/boot-validation/linux-build.md) | **None for the 20 setup C files.** The packaged rcc compiled all 20 with `-m16`. The replay reused existing assembly objects and the protected-mode kernel payload. GNU `ld` linked the setup stage, `objcopy` converted it to a flat binary, and Linux's image builder packaged the boot image. |
| [Desktop kernel rebuild scripts](desktop/kernel) and [AArch64 source build](docs/boot-validation/linux-build.md) | GCC is the host compiler (`HOSTCC=gcc`) for build utilities that run on the build machine. The target C compiler is rcc. The scripts also use separate GNU binutils. |
| [RISC-V 64 source build](docs/boot-validation/linux-build.md) | rcc compiled RV64 C. The local dispatcher sent the RV32 compatibility vDSO files to `riscv64-linux-gnu-gcc`. |
| [SQLite Tcl tests](docs/validation/applications.md) | GCC ran the configure compiler checks and built host-side generators. rcc compiled the tested C code in `testfixture`. |
| [PostgreSQL 16.4](docs/validation/evidence/postgresql-16.4.txt) and [FFmpeg 6.1](docs/validation/evidence/ffmpeg-6.1.txt) | The recorded C compiler for both builds was rcc. For the tested FFmpeg build, rcc was also the recorded link driver. The separate FFmpeg control used GCC for both. |
| [Libc example](#compile-with-rcc-and-link-with-libc) and [GDB test](docs/validation/toolchain.md#dwarf-debugging) | GCC is the final link driver for objects already compiled by rcc. The libc example uses it to add system startup code and libc. The GDB test uses GCC with `-nostdlib`; the GNU linker preserves the DWARF sections. The [first quick-start example](#compile-and-link-with-rcc-alone) uses rcc's integrated linker instead. |
| [Compiler comparisons](scripts/test_wsl.sh) and [SQLite timing](docs/validation/benchmarks.md) | GCC builds separate reference binaries. In the comparison script, it also assembles the startup stubs for the GCC reference executables. The [GCC torture replay](docs/validation/gcc-torture.md) takes its tests from GCC's source tree but runs them with rcc. |
| [QEMU 9.0.0 test build](docs/validation/evidence/qemu-9.0.0-build.txt) | The recorded host C compiler and link driver were rcc. The link used GNU `ld.bfd`, which is part of binutils, not the GCC C compiler. |
