__attribute__((noinline)) unsigned step(unsigned i) { return i+1; }
__attribute__((noinline)) unsigned previous(unsigned i, unsigned n) {
    unsigned prev = i;
    while (n--) { prev = i; i = step(i); }
    return prev;
}
int main(void) { return previous(7, 3) != 9; }
