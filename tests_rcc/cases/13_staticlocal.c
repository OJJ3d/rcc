#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int counter(void){ static int c; c++; return c; }
static int arrfn(void){ static int a[3]={1,2,3}; a[0]++; return a[0]; }
static int hidden(void){ static int v=40; v+=2; return v; }
void _start(void){
 CHECK(counter()==1);
 CHECK(counter()==2);
 CHECK(arrfn()==2);
 CHECK(counter()==3);
 CHECK(arrfn()==3);
 CHECK(hidden()==42);
 CHECK(hidden()==44);
 CHECK(counter()==4);
 ex(fails);
}
