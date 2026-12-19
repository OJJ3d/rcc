#!/bin/bash
set -u
workspace="$HOME/k"
cd "$workspace/linux-6.9" || exit 1
echo "=== pkgconfig ==="
find "$workspace/libelf" -name '*.pc' -o -name 'libelf.so' | head
scripts/config --disable X86_KERNEL_IBT
scripts/config --disable MITIGATION_RETPOLINE
scripts/config --disable MITIGATION_RETHUNK
scripts/config --disable MITIGATION_SLS
make olddefconfig >/dev/null
grep -nE 'CONFIG_(X86_KERNEL_IBT|OBJTOOL|MITIGATION_RETPOLINE|UNWINDER)' .config || true
export PKG_CONFIG_PATH="$workspace/libelf/usr/lib/x86_64-linux-gnu/pkgconfig"
export PKG_CONFIG_SYSROOT_DIR="$workspace/libelf"
export LD_LIBRARY_PATH="$workspace/libelf/usr/lib/x86_64-linux-gnu"
echo "=== one file ==="
make -j1 CC="$workspace/ccwrap" init/main.o > "$workspace/one.log" 2>&1
echo "one exit=$?"
tail -25 "$workspace/one.log"
echo "=== vmlinux ==="
timeout 1500 make -j8 CC="$workspace/ccwrap" vmlinux > "$workspace/build.log" 2>&1
echo "build exit=$?"
tail -100 "$workspace/build.log"
