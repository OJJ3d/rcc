#!/bin/bash
set -u
cd /home/olive/k/linux-6.9 || exit 1
echo "=== arch/Kconfig 55-95 ==="
sed -n '55,95p' arch/Kconfig
echo "=== all OBJTOOL occurrences with 3 lines context ==="
grep -rn -B3 -A3 'select OBJTOOL' --include='Kconfig*' arch lib kernel | head -80
echo "=== current IBT/RETPOLINE==="
grep -nE 'CONFIG_(X86_KERNEL_IBT|X86_CET|MITIGATION_RETPOLINE|MITIGATION_RETHUNK|MITIGATION_SLS|OBJTOOL|HAVE_STATIC_CALL_INLINE|HAVE_UACCESS_VALIDATION)=' .config || true
