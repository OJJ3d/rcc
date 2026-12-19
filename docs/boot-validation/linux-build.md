# Linux 6.9 build and boot validation

The AArch64 and RISC-V 64 source builds used the clean rcc compiler revision [`839e78e`](https://github.com/OJJ3d/rcc/commit/839e78e955bbf3fa2ae0583c981da21405f9e618) and disabled the compiler object cache. Both produced a Linux image. The AArch64 image reached userspace. In this specific clean RISC-V run, the kernel printed its boot banner but did not reach the expected userspace marker. The build also used GCC for the RV32 compatibility vDSO. This run is separate from the successful RISC-V graphical desktop boot.

| Target | Build log | Config | Build report and boot log |
| --- | --- | --- | --- |
| AArch64 | [Full log](../validation/evidence/linux-6.9-aarch64.build.log) | [Config](../validation/evidence/linux-6.9-aarch64.config) | [Report](../validation/evidence/linux-6.9-aarch64.report.txt), [userspace boot](../validation/evidence/linux-6.9-aarch64.boot.log) |
| RISC-V 64 | [Full log](../validation/evidence/linux-6.9-riscv64.build.log) | [Config](../validation/evidence/linux-6.9-riscv64.config) | [Report](../validation/evidence/linux-6.9-riscv64.report.txt), [incomplete boot](../validation/evidence/linux-6.9-riscv64.boot.log) |

The logs and configs replace local paths and the host name where present. The reports retain the original config and image hashes.

## Linux x86 real-mode setup

The archived rcc v0.1.1 candidate from [`94f6f2f`](https://github.com/OJJ3d/rcc/commit/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b) rebuilt **20 Linux 6.9 setup C translation units with `-m16`**, without handing their compilation to GCC. The resulting `setup.bin` was **27,836 bytes**, below the 32 KiB limit. The x86-64 image built with that stage reached Linux userspace and launched the VNC server and `xterm` under stock QEMU.

- [Compiler objects, image checksums, and serial transcript excerpt](../validation/evidence/native-m16.txt)
- [Kernel configuration used for the replay](../validation/evidence/linux-6.9-x86.config), with the local initramfs specification path redacted
- [16-bit encoder](https://github.com/OJJ3d/rcc/blob/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b/src/asm/encode.rs#L2165-L2182) and [target tests](https://github.com/OJJ3d/rcc/blob/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b/src/driver_tests.rs#L165-L185)

The replay used the C inputs and compiler flags recorded in Kbuild's `arch/x86/boot/.*.cmd` files. It invoked the packaged rcc directly, replaced the C objects in the setup link, reused the existing assembly objects, and ran GNU `ld` and `objcopy`. Linux's `arch/x86/boot/tools/build` combined the new setup stage with the existing `vmlinux.bin` and `zoffset.h`. The boot used the existing desktop initramfs.

This proves native C compilation of the x86 real-mode stage and a boot with that stage. It is not a clean build of the full kernel. The separate [three-architecture desktop test](../../README.md#linux-desktop-boot-results) used existing images.
