#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Pt{int x; int y;};
struct Nest{struct Pt p; int z;};
int g1=42;
int garr[3]={1,2,3};
int gpart[4]={9};
struct Pt gp={.x=3,.y=4};
struct Nest gn={{5,6},7};
struct Nest gn2={.p={.x=8,.y=9},.z=10};
char gstr[]="hello";
const char *gptr="world";
char gmat[2][4]={"ab","cd"};
int gflat[2][3]={1,2,3,4,5,6};
static int zg;
const int table[3]={30,20,10};
int gneg=-17;
void _start(void){
 CHECK(g1==42);
 CHECK(garr[0]==1 && garr[2]==3);
 CHECK(gpart[0]==9 && gpart[1]==0 && gpart[3]==0);
 CHECK(gp.x==3 && gp.y==4);
 CHECK(gn.p.x==5 && gn.p.y==6 && gn.z==7);
 CHECK(gn2.p.x==8 && gn2.p.y==9 && gn2.z==10);
 CHECK(gstr[0]=='h' && gstr[4]=='o' && gstr[5]==0);
 CHECK(gptr[0]=='w' && gptr[4]=='d');
 CHECK(gmat[1][0]=='c' && gmat[0][1]=='b');
 CHECK(gflat[1][2]==6 && gflat[0][1]==2);
 CHECK(zg==0);
 CHECK(table[1]==20);
 CHECK(gneg==-17);
 ex(fails);
}
