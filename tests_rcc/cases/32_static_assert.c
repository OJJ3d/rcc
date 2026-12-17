#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
_Static_assert(sizeof(int)==4,"int size");
_Static_assert(sizeof(char)==1,"char size");
struct SA{char c; int i;};
_Static_assert(sizeof(struct SA)==8,"sa size");
_Static_assert(sizeof(long long)==8,"ll size");
void _start(void){
 _Static_assert(1,"ok");
 _Static_assert(sizeof(long long)==8,"ll in fn");
 CHECK(sizeof(struct SA)==8);
 CHECK(1);
 ex(fails);
}
