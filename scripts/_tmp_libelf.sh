#!/bin/bash
set -u
echo "=== headers/libs ==="
ls -l /usr/include/gelf.h /usr/include/libelf.h 2>&1 || true
ldconfig -p 2>/dev/null | grep -i 'libelf' || true
echo "=== sudo ==="
sudo -n true 2>&1 && echo SUDO_OK || echo SUDO_NO
echo "=== apt cache ==="
apt-cache policy libelf-dev 2>/dev/null | head -8
