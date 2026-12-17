#!/bin/bash
# temporary: fetch linux 6.9 and prepare a 64-bit tinyconfig
set -u
mkdir -p /home/olive/k
cd /home/olive/k || exit 1
if [ ! -f linux-6.9.tar.xz ]; then
  curl -fL --retry 3 -o linux-6.9.tar.xz https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-6.9.tar.xz || exit 1
fi
if [ ! -d linux-6.9 ]; then
  tar -xf linux-6.9.tar.xz || exit 1
fi
cd linux-6.9 || exit 1
make mrproper >/dev/null 2>&1
make tinyconfig
scripts/config --enable 64BIT
scripts/config --enable PRINTK
scripts/config --enable TTY
scripts/config --enable SERIAL_8250
scripts/config --enable SERIAL_8250_CONSOLE
scripts/config --enable BINFMT_ELF
scripts/config --enable BLK_DEV_INITRD
scripts/config --enable RD_GZIP
scripts/config --enable EARLY_PRINTK
scripts/config --disable WERROR
scripts/config --disable UNWINDER_ORC
scripts/config --enable UNWINDER_FRAME_POINTER
scripts/config --disable STACK_VALIDATION
make olddefconfig
echo "=== config summary ==="
grep -E 'CONFIG_(64BIT|X86_64|CC_IS|SMP|MODULES|JUMP_LABEL|RETPOLINE|MITIGATION_RETPOLINE|STACKPROTECTOR|UNWINDER|STACK_VALIDATION|DEBUG_INFO|KASAN|KCSAN|UBSAN|LTO|CFI|RANDOMIZE_BASE|FTRACE|BPF_SYSCALL)=' .config | sort
