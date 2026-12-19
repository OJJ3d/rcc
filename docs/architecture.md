# Compiler architecture

The [driver](../src/main.rs) selects the [target](../src/target.rs) and runs the [preprocessor](../src/preproc.rs) and [parser](../src/parser.rs). [Lowering](../src/lower) turns the parsed program into an [intermediate representation](../src/ir.rs), which the [optimizer](../src/opt.rs) transforms before code generation.

The [x86 generator](../src/codegen) handles x86 and x86-64, including the `-m16` mode. [AArch64](../src/aarch64) and [RISC-V 64](../src/riscv64) have their own backends. The [ELF writer](../src/elf.rs), [linker](../src/linker), and [DWARF emitter](../src/dwarf.rs) handle objects, executables, and debug metadata.

The [lockfile](../Cargo.lock) lists only rcc. The compiler still relies on a host toolchain or sysroot for some build workflows. See [known limits](limitations.md).
