#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int out=0;
 int a=20; int b=22;
 __asm__ volatile("addl %2, %0":"=r"(out):"0"(a),"r"(b));
 CHECK(out==42);
 int x=5;
 __asm__ volatile("incl %0":"+m"(x));
 CHECK(x==6);
 int y=0;
 __asm__ volatile("movl $7, %0":"+m"(y));
 CHECK(y==7);
 int z=10;
 __asm__ volatile("subl %2, %0":"=r"(z):"0"(z),"r"(3));
 CHECK(z==7);
 int w=0;
 __asm__ volatile("xorl %2, %0":"=r"(w):"0"(w),"r"(255));
 CHECK(w==255);
 int mvar=1;
 __asm__ volatile("":::"memory");
 mvar=2;
 CHECK(mvar==2);
 int q=100;
 __asm__ volatile("addl $5, %0":"+r"(q));
 CHECK(q==105);
 ex(fails);
}
