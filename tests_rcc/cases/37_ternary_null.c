#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

static int *pick_ptr(int cond,int *p){ return cond ? p : (void*)0; }
static int *pick_null(int cond,int *p){ return cond ? (void*)0 : p; }
static const char *pick_str(int cond,const char *s){ return cond ? s : 0; }

void _start(void){
 int x=77;
 int *px=&x;
 CHECK(pick_ptr(0,px)==0);
 CHECK(pick_ptr(1,px)==px);
 CHECK(pick_ptr(1,px)!=0);
 CHECK(pick_null(0,px)==px);
 CHECK(pick_null(1,px)==0);
 CHECK(pick_str(0,"abc")==0);
 CHECK(pick_str(1,"abc")!=0);
 const char *s=pick_str(1,"abc");
 CHECK(s[0]=='a' && s[2]=='c');
 int y=5;
 int *q = (y>3) ? &y : 0;
 CHECK(q==&y);
 int *r = (y<3) ? &y : 0;
 CHECK(r==0);
 ex(fails);
}
