#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
enum Color{RED,GREEN=5,BLUE,NEG=-3,BIG=100};
enum Small{A1=1,A2=2};
void _start(void){
 CHECK(RED==0); CHECK(GREEN==5); CHECK(BLUE==6); CHECK(NEG==-3); CHECK(BIG==100);
 CHECK(NEG<RED); CHECK(BLUE>GREEN); CHECK(BIG>BLUE);
 CHECK(A1==1 && A2==2);
 enum Color c=BLUE; CHECK(c==6);
 c=GREEN; CHECK(c==5);
 int arr[]={[GREEN]=20,[RED]=10};
 CHECK(arr[5]==20); CHECK(arr[0]==10); CHECK(arr[1]==0);
 CHECK(sizeof(arr)==6*sizeof(int));
 int sum=RED+GREEN+BLUE+NEG+BIG;
 CHECK(sum==108);
 ex(fails);
}
