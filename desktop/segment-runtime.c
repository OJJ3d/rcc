#include <asm/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>
extern unsigned long rd(unsigned long *);
extern unsigned long mem(unsigned long *);
extern void wr(unsigned long *, unsigned long);
int main(void) {
    unsigned long words[2] = {11, 42}, old;
    unsigned long *offset = (unsigned long *)sizeof(unsigned long);
    if (syscall(SYS_arch_prctl, ARCH_GET_GS, &old) ||
        syscall(SYS_arch_prctl, ARCH_SET_GS, words)) return 2;
    int bad = rd(offset) != 42 || mem(offset) != 42;
    wr(offset, 73);
    if (syscall(SYS_arch_prctl, ARCH_SET_GS, old)) return 3;
    return bad || words[1] != 73 || words[0] != 11;
}
