# Comparison with Claude's C Compiler

rcc and CCC are independent Rust compilers. This compares documented capabilities and published experiments. It is not a head-to-head correctness or performance benchmark.

| Capability | rcc | CCC |
| --- | --- | --- |
| Implementation | Rust | Rust |
| Third-party Rust dependencies | [None](../Cargo.lock) | [None listed](https://github.com/anthropics/claudes-c-compiler/blob/6f1b99acb2f4ec2414592136c2009fe7713deec3/Cargo.toml) |
| Architecture targets | x86, x86-64, AArch64, RISC-V 64 | i686, x86-64, AArch64, RISC-V 64 |
| Linux x86 real-mode C | [`-m16` rebuilt 20 setup objects; the resulting image booted](boot-validation/linux-build.md) | [Anthropic used GCC for this stage](https://www.anthropic.com/engineering/building-c-compiler#evaluation). The source README documents the `gcc_m16` fallback. |
| Integrated ELF assembler and linker | [Implemented; static executable verified](validation/toolchain.md) | The [source README](https://github.com/anthropics/claudes-c-compiler/blob/6f1b99acb2f4ec2414592136c2009fe7713deec3/README.md#assembler-and-linker-modes) documents built-in modes. Anthropic's report describes them as immature and says its demo used GCC tools. |
| DWARF | [Object sections and a source breakpoint verified](validation/toolchain.md#dwarf-debugging) | The source README documents `-g`. |
| Linux 6.9 | [Booted on three architectures](../README.md#linux-desktop-boot-results); the newly replayed x86 build covers the setup C stage | Anthropic reports bootable kernels on x86, ARM, and RISC-V. |
| Graphical desktop, networking, and disk persistence | [Guest validation](../README.md#qemu-guest-tests) | Comparable results were not established in the sources below. |
| Recorded AI spend | [$5.90 in OpenCode counters through the release audit](development-cost.md#release-audit) | [Just under $20,000 in API costs](https://www.anthropic.com/engineering/building-c-compiler#evaluation) |
| Historical estimated paid API spend | [$101.89 for the original rcc audit only](development-cost.md#original-audit) | Anthropic reports API cost directly. |

Sources: [Anthropic's research report](https://www.anthropic.com/engineering/building-c-compiler), [pinned CCC source](https://github.com/anthropics/claudes-c-compiler/tree/6f1b99acb2f4ec2414592136c2009fe7713deec3), and [CCC Linux build instructions](https://github.com/anthropics/claudes-c-compiler/blob/6f1b99acb2f4ec2414592136c2009fe7713deec3/BUILDING_LINUX.txt).
