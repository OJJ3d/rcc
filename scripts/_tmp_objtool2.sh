#!/bin/bash
set -u
cd /home/olive/k/linux-6.9 || exit 1
for spec in arch/x86/Kconfig:1835:1860 arch/x86/Kconfig:2510:2540 arch/x86/Kconfig:2595:2610 arch/Kconfig:1205:1220 arch/Kconfig:1475:1490; do
  f=${spec%%:*}; rest=${spec#*:}; a=${rest%%:*}; b=${rest##*:}
  echo "===== $f $a-$b ====="
  sed -n "${a},${b}p" "$f"
done
echo "=== matching enabled selectors ==="
grep -nE 'CONFIG_(X86_KERNEL_IBT|MITIGATION_RETHUNK|MITIGATION_SLS|X86_USER_SHADOW_STACK|STACK_VALIDATION|FUNCTION_ALIGNMENT|HAVE_NOINSTR_HACK|NOINSTR|KCSAN|KCOV|GCOV|FTRACE|LIVEPATCH|KPROBES|JUMP_LABEL|HAVE_JUMP_LABEL_HACK)=' .config || true
