# RCC Linux desktop experiment

In WSL run `~/work/rcc-headed/desktop/run riscv64` or double-click `Start RCC Linux.cmd` in Downloads. The launcher checks the kernel and initramfs hashes against the last successful boot test. Closing the viewer disconnects. RCC Linux > Shut down powers off and discards the guest's RAM filesystem.

The fork starts at 5ba79caf6c7b16f097400827715f795b6db3057e. `kernels/` contains private copies of the Linux 6.9 build trees. `vm-ARCH/` holds local Ubuntu 24.04 packages, an extracted root, desktop.cpio and logs. Stock QEMU and TigerVNC viewer run in WSL. The guest runs Xtigervnc, JWM, xterm and xclock. The host VNC forward listens on loopback only (15911 riscv64, 15912 arm64, 15913 amd64), without authentication. Clipboard sharing is off.

From this fork, build RCC with `cargo build --release -j4` and run `desktop/check-visibility`. `desktop/rv-build` force-compiles the RV64 vDSO and its offset consumers, then relinks the cached #19 kernel objects with GNU ld. The cached RV32 compatibility vDSO is from GCC. `desktop/kernel arm` and `desktop/rebuild-x86` configure desktop services and force new vDSO objects in the corresponding kernel copies. Host build tools use GCC. These are incremental experiments.

For ARCH in riscv64, arm64, amd64, use `desktop/pack ARCH`, `desktop/test-boot ARCH`, then `desktop/run ARCH`. Packing compares BusyBox and the loader against the original package bytes. The startup test requires a clock result, a live X server and desktop processes. Check the actual viewer for input and rendering. Old diagnostic logs in vm/probe*.log document the earlier vDSO fault; the launcher uses only vm-ARCH/ images.
