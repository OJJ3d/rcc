#!/bin/bash
set -u
workspace="$HOME/k"
cd "$workspace/linux-6.9" || exit 1
echo "=== objtool Makefile ==="
sed -n '1,80p' tools/objtool/Makefile
echo "=== zlib ==="
ls -l /usr/include/zlib.h 2>&1 || true
echo "=== fetch libelf-dev ==="
cd "$workspace" || exit 1
apt-get download libelf-dev >"$workspace/apt.log" 2>&1 || { cat "$workspace/apt.log"; exit 1; }
ls -l libelf-dev*.deb
rm -rf libelf
mkdir libelf
dpkg-deb -x libelf-dev*.deb libelf
find libelf -name 'gelf.h' -o -name 'libelf.so*' | head
