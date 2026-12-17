#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int sumv(int n,int a[n]){ int s=0; for(int i=0;i<n;i++) s+=a[i]; return s; }
void _start(void){
 int n=5;
 int a[n];
 for(int i=0;i<n;i++) a[i]=i;
 CHECK(sumv(n,a)==10);
 CHECK(sizeof(a)==5*sizeof(int));
 int rows=2; int cols=3;
 int m[rows][cols];
 for(int i=0;i<rows;i++) for(int j=0;j<cols;j++) m[i][j]=i*10+j;
 CHECK(m[1][2]==12);
 {
  int n2=3;
  int b[n2];
  b[0]=7; b[1]=8; b[2]=9;
  CHECK(sumv(n2,b)==24);
 }
 int c[4];
 c[3]=44;
 CHECK(c[3]==44 && sizeof(c)==16);
 int dyn=2;
 int e[dyn+2];
 e[3]=33;
 CHECK(e[3]==33 && sizeof(e)==16);
 ex(fails);
}
