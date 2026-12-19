# Known limits

- The real-mode Linux replay recompiled the C setup stage and reused existing assembly objects and the kernel payload. The separate [AArch64 and RISC-V 64 source builds](boot-validation/linux-build.md) used an earlier compiler revision.
- The desktop images and kernel trees are local prerequisites. Cold boots were not uniformly reliable, and the [guest tests](../README.md#qemu-guest-tests) record failures.
- The [rcc-built QEMU test](validation/applications.md) covered emulator startup and QMP, not a successful guest boot in those binaries.
- The [FFmpeg FATE run](validation/applications.md) had failures. The [GCC torture replay](validation/gcc-torture.md) does not implement DejaGnu's full test semantics.
- The [DWARF smoke test](validation/toolchain.md#dwarf-debugging) verified line information in objects and used GNU tools to link the debug executable. The integrated linker did not retain debug sections in the separately tested static executable.
- SQLite and PostgreSQL results came from specific local builds. They do not establish compatibility with every upstream configuration.
