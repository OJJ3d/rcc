#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Pt{int x; int y; int z;};
struct Wrap{struct Pt p; int tag;};
void _start(void){
 struct Pt p={.z=3,.x=1};
 CHECK(p.x==1 && p.y==0 && p.z==3);
 int a[10]={[3]=99,[7]=77};
 CHECK(a[3]==99 && a[7]==77 && a[0]==0 && a[9]==0);
 char s[6]={[5]='x',[0]='a'};
 CHECK(s[0]=='a' && s[5]=='x' && s[1]==0);
 struct Wrap w={.tag=9,.p={.y=2,.x=1}};
 CHECK(w.tag==9 && w.p.x==1 && w.p.y==2 && w.p.z==0);
 int m[3][3]={[1][1]=55};
 CHECK(m[1][1]==55 && m[0][0]==0);
 struct Pt arr[3]={[2]={3,4,5}};
 CHECK(arr[2].x==3 && arr[2].z==5 && arr[0].x==0);
 int b[]={[2]=5,[0]=1};
 CHECK(b[0]==1 && b[1]==0 && b[2]==5);
 ex(fails);
}
