#!/bin/bash
set -u
cd /home/olive/k/linux-6.9 || exit 1
echo "=== selected config ==="
grep -nE 'CONFIG_(PRINTK|TTY|SERIAL_8250|SERIAL_8250_CONSOLE|BINFMT_ELF|BLK_DEV_INITRD|RD_GZIP|EARLY_PRINTK|WERROR|UNWINDER_ORC|UNWINDER_FRAME_POINTER|UNWINDER_GUESS|STACK_VALIDATION|64BIT|X86_64|SMP|MODULES|JUMP_LABEL|RETPOLINE|MITIGATION_RETPOLINE|STACKPROTECTOR)=' .config || true
echo "=== tree ==="
du -sh /home/olive/k/linux-6.9
echo "=== ccwrap ==="
cat > /home/olive/k/ccwrap <<'EOF'
#!/bin/bash
for a in "$@"; do
  case "$a" in
    *.S|*.s) exec gcc "$@";;
  esac
done
exec /mnt/c/Users/olive/.local/share/opencode/worktree/4ddbcf/curious-wizard/rcc/target/release/rcc "$@"
EOF
chmod +x /home/olive/k/ccwrap
/home/olive/k/ccwrap --version | head -1
echo "=== single file build (init/main.o) ==="
make -j1 V=1 CC=/home/olive/k/ccwrap init/main.o > /home/olive/k/one.log 2>&1
echo "exit=$?"
tail -40 /home/olive/k/one.log
