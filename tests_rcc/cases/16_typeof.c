#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int ix=5;
 typeof(ix) a=42;
 CHECK(a==42);
 typeof(ix+1) b=7;
 CHECK(b==7);
 double dx=0.0;
 typeof(dx) d=2.5;
 CHECK(d==2.5);
 int arr[5];
 typeof(arr) arr2;
 CHECK(sizeof(arr2)==sizeof(arr));
 arr2[0]=9;
 CHECK(arr2[0]==9);
 int *p=&ix;
 typeof(p) q=p;
 CHECK(*q==5);
 int i=3;
 typeof(i++) t=10;
 CHECK(i==3);
 CHECK(t==10);
 const int ci=1;
 typeof(ci) ci2=2;
 CHECK(ci2==2);
 CHECK(sizeof(typeof(1LL))==8);
 CHECK(sizeof(typeof('a'))==sizeof(int));
 ex(fails);
}
