#!/bin/bash
set -u
cat > /home/olive/k/ccwrap <<'EOF'
#!/bin/bash
# Dispatch hand-written assembly to gcc; everything else to rcc.
skip=0
for a in "$@"; do
  if [ "$skip" = 1 ]; then skip=0; continue; fi
  case "$a" in
    -o) skip=1; continue;;
    -*) continue;;
    *.S|*.s) exec gcc "$@";;
  esac
done
exec /mnt/c/Users/olive/.local/share/opencode/worktree/4ddbcf/curious-wizard/rcc/target/release/rcc "$@"
EOF
chmod +x /home/olive/k/ccwrap
cd /home/olive/k/linux-6.9 || exit 1
echo "=== one file ==="
make -j1 CC=/home/olive/k/ccwrap init/main.o > /home/olive/k/one.log 2>&1
echo "one exit=$?"
tail -15 /home/olive/k/one.log
echo "=== vmlinux ==="
timeout 1500 make -j8 CC=/home/olive/k/ccwrap vmlinux > /home/olive/k/build.log 2>&1
echo "build exit=$?"
tail -80 /home/olive/k/build.log
