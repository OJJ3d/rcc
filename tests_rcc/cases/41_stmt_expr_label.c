#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

unsigned long find_next(const unsigned long *addr, unsigned long nbits, unsigned long start) {
    return ({
        unsigned long mask, idx, tmp, sz = (nbits), __start = (start);
        if (__start >= sz)
            goto out;
        mask = ~0UL << (__start & 63);
        idx = __start / 64;
        for (tmp = (addr[idx] & mask); !tmp; tmp = addr[idx]) {
            if ((idx + 1) * 64 >= sz)
                goto out;
            idx++;
        }
        if (idx * 64 + __builtin_ctzl(tmp) < sz)
            sz = idx * 64 + __builtin_ctzl(tmp);
    out:
        sz;
    });
}

unsigned long find_next_early(const unsigned long *addr, unsigned long nbits, unsigned long start) {
    return ({
        unsigned long sz = nbits;
        if (start >= sz)
            goto done;
        if (!(addr[start / 64] & (1UL << (start & 63))))
            goto done;
        sz = start;
    done:
        sz;
    });
}

void _start(void){
  unsigned long bits[2] = { 1UL << 3, 1UL << 5 };
  CHECK(find_next(bits, 128, 0) == 3);
  CHECK(find_next(bits, 128, 4) == 69);
  CHECK(find_next(bits, 128, 69) == 69);
  CHECK(find_next(bits, 1, 1) == 1);
  CHECK(find_next(bits, 128, 128) == 128);
  CHECK(find_next_early(bits, 128, 0) == 128);
  CHECK(find_next_early(bits, 128, 3) == 3);
  ex(fails);
}
