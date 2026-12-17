#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

struct idt_bits {
  unsigned short ist : 3, zero : 5, type : 5, dpl : 2, p : 1;
} __attribute__((packed));

struct idt_data {
  unsigned int vector;
  unsigned int segment;
  struct idt_bits bits;
  const void *addr;
};

static const struct idt_data early[] = {
  { .vector = 1, .segment = 0x10, .bits.ist = 0, .bits.type = 0xe, .bits.dpl = 0, .bits.p = 1, .addr = (void *)0x1234 },
  { .vector = 3, .segment = 0x10, .bits.ist = 0, .bits.type = 0xe, .bits.dpl = 3, .bits.p = 1, .addr = (void *)0x5678 },
};

void _start(void){
  CHECK(sizeof(struct idt_bits) == 2);
  CHECK(early[0].vector == 1);
  CHECK(early[0].segment == 0x10);
  CHECK(early[0].bits.ist == 0);
  CHECK(early[0].bits.type == 0xe);
  CHECK(early[0].bits.dpl == 0);
  CHECK(early[0].bits.p == 1);
  CHECK((unsigned long)early[0].addr == 0x1234UL);
  CHECK(early[1].vector == 3);
  CHECK(early[1].bits.dpl == 3);
  CHECK(early[1].bits.type == 0xe);
  CHECK(early[1].bits.p == 1);
  CHECK((unsigned long)early[1].addr == 0x5678UL);
  CHECK(*(const unsigned short *)&early[0].bits == 0x8e00);
  CHECK(*(const unsigned short *)&early[1].bits == 0xee00);
  const unsigned char *bp = (const unsigned char *)&early[0].bits;
  CHECK(bp[0] == 0x00 && bp[1] == 0x8e);
  ex(fails);
}
