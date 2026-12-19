# rcc v0.1.1

rcc v0.1.1 fixes `_Bool` constant conversions and GNU nested-function trampolines on x86-64. It also rejects `switch` expressions with a non-integer type. The source tree now includes the `headed-os` QEMU desktop experiment and its validation scripts.

## Downloads

The Linux x86-64 archive, `rcc-0.1.1-linux-x86_64.tar.gz`, contains a statically linked compiler, C headers, and license notices. Verify the archive with `sha256sum -c SHA256SUMS` before extracting it. Keep `bin/` and `include/` together. The [quick start](README.md#quick-start) shows how to compile and link a freestanding program with rcc alone and how to link a program that uses libc.

The archive provides an x86-64 host executable. The compiler can also emit objects for 32-bit x86, AArch64, and 64-bit RISC-V. The QEMU kernels and guest filesystems are separate from this download.

## Validation

On x86-64 Linux under WSL, 161 Rust tests and 397 GCC comparison checks passed. The extracted compiler built both README examples and passed ELF visibility and relocation checks for x86-64, AArch64, and RISC-V 64.

The packaged compiler rebuilt the 20 C files in the Linux 6.9 x86 real-mode setup stage using `-m16`. An image combining that stage with existing kernel components booted under QEMU. Separate existing guest images accepted a fresh keyboard challenge on x86-64, AArch64, and RISC-V 64. The [README](README.md#linux-desktop-boot-results) links the boot, networking, and disk persistence evidence.

## Roll back

Point `CC` and `PATH` to your previous compiler, such as the [v0.1.0 binary](https://github.com/OJJ3d/rcc/releases/tag/v0.1.0). Clean and rebuild any objects and executables produced with v0.1.1. No data migration is needed.
