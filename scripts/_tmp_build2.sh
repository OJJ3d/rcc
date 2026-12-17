#!/bin/bash
set -u
cd /home/olive/k/linux-6.9 || exit 1
echo "=== pkgconfig ==="
find /home/olive/k/libelf -name '*.pc' -o -name 'libelf.so' | head
scripts/config --disable X86_KERNEL_IBT
scripts/config --disable MITIGATION_RETPOLINE
scripts/config --disable MITIGATION_RETHUNK
scripts/config --disable MITIGATION_SLS
make olddefconfig >/dev/null
grep -nE 'CONFIG_(X86_KERNEL_IBT|OBJTOOL|MITIGATION_RETPOLINE|UNWINDER)' .config || true
export PKG_CONFIG_PATH=/home/olive/k/libelf/usr/lib/x86_64-linux-gnu/pkgconfig
export PKG_CONFIG_SYSROOT_DIR=/home/olive/k/libelf
export LD_LIBRARY_PATH=/home/olive/k/libelf/usr/lib/x86_64-linux-gnu
echo "=== one file ==="
make -j1 CC=/home/olive/k/ccwrap init/main.o > /home/olive/k/one.log 2>&1
echo "one exit=$?"
tail -25 /home/olive/k/one.log
echo "=== vmlinux ==="
timeout 1500 make -j8 CC=/home/olive/k/ccwrap vmlinux > /home/olive/k/build.log 2>&1
echo "build exit=$?"
tail -100 /home/olive/k/build.log
