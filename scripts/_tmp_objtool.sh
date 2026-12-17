#!/bin/bash
set -u
cd /home/olive/k/linux-6.9 || exit 1
echo "=== objtool-related config ==="
grep -nE 'OBJTOOL|STACK_VALIDATION|UNWINDER|IBT|SHADOW_STACK|RETHUNK|SLS|RETPOLINE|CFI|LTO|FTRACE|X86_KERNEL' .config || true
echo "=== Kconfig defines ==="
grep -rn 'config OBJTOOL' --include='Kconfig*' . | head
echo "--- select OBJTOOL ---"
grep -rn 'select OBJTOOL' --include='Kconfig*' . | head -20
echo "--- depends/def_bool near OBJTOOL ---"
for f in $(grep -rl 'config OBJTOOL' --include='Kconfig*' .); do echo "## $f"; grep -n -A8 'config OBJTOOL' "$f"; done
