#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
union U{int i; float f; unsigned char b[4]; short s[2];};
struct HasU{int tag; union U u;};
void _start(void){
 union U u; u.i=0x01020304;
 CHECK(u.b[0]==0x04 && u.b[1]==0x03 && u.b[3]==0x01);
 CHECK(u.s[0]==0x0304);
 u.f=1.0f;
 CHECK(u.f==1.0f);
 CHECK(u.i==0x3f800000);
 union U arr[2];
 arr[0].i=5; arr[1].i=7;
 CHECK(arr[0].i+arr[1].i==12);
 struct HasU h; h.tag=2; h.u.i=33;
 CHECK(h.tag==2 && h.u.i==33);
 h.u.b[0]=0x2A;
 CHECK(sizeof(union U)==4);
 union U z; z.i=0; z.b[3]=0x7F;
 CHECK(z.i==0x7f000000);
 ex(fails);
}
