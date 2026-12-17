#!/bin/bash
set -u
cd /home/olive/k/linux-6.9 || exit 1
echo "=== objtool Makefile ==="
sed -n '1,80p' tools/objtool/Makefile
echo "=== zlib ==="
ls -l /usr/include/zlib.h 2>&1 || true
echo "=== fetch libelf-dev ==="
cd /home/olive/k || exit 1
apt-get download libelf-dev >/home/olive/k/apt.log 2>&1 || { cat /home/olive/k/apt.log; exit 1; }
ls -l libelf-dev*.deb
rm -rf libelf
mkdir libelf
dpkg-deb -x libelf-dev*.deb libelf
find libelf -name 'gelf.h' -o -name 'libelf.so*' | head
