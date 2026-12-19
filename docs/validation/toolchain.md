# ELF linking and DWARF

The smoke tests used the rcc v0.1.1 archive built from [`94f6f2f`](https://github.com/OJJ3d/rcc/commit/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b) on x86-64 Linux under WSL.

## ELF linking

The [integrated linker](https://github.com/OJJ3d/rcc/tree/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b/src/linker) produced an x86-64 static ELF executable from the following input. Running it exited with status 0. The [linker tests](https://github.com/OJJ3d/rcc/blob/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b/src/linker/tests.rs) also cover static entry points, archive extraction, relocations, and symbol resolution.

```sh
cat > dwarf.c <<'EOF'
void _start(void) {
	__asm__ volatile("syscall" : : "a"(60L), "D"(0L) : "rcx", "r11", "memory");
	__builtin_unreachable();
}
EOF
"$RCC" -O0 -nostdlib -static -no-pie dwarf.c -o elf-smoke
./elf-smoke
```

## DWARF debugging

The [DWARF emitter](https://github.com/OJJ3d/rcc/blob/94f6f2fca7ec916fdbaf83b2b465cf906d12d25b/src/dwarf.rs) put `.debug_info`, `.debug_line`, and `.debug_abbrev` in the object. GDB stopped on the requested source line. See the [readelf and GDB transcript](evidence/dwarf.txt).

```sh
"$RCC" -O0 -g -c dwarf.c -o dwarf.o
readelf -SW dwarf.o
gcc -nostdlib -static -no-pie dwarf.o -o dwarf
gdb -nx -q -batch -ex 'set debuginfod enabled off' \
	-ex 'break dwarf.c:2' -ex run -ex bt -ex continue --args ./dwarf
```

This test links the debug object with GNU tools. The integrated-linker smoke test did not retain those debug sections in its executable.
