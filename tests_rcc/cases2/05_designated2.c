static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Pt{int x; int y; int z;};
struct DeepInner{int a; int b;};
struct DeepMid{struct DeepInner in; int m;};
struct Deep{struct DeepMid mid; int tag;};
struct Holder{struct Pt pts[4]; int n;};
static struct Deep gdeep={.tag=9,.mid={.m=3,.in={.b=22,.a=11}}};
void _start(void){
 CHECK(gdeep.tag==9 && gdeep.mid.m==3 && gdeep.mid.in.a==11 && gdeep.mid.in.b==22);
 struct Deep d={.mid.in.b=5,.tag=1,.mid.m=2,.mid.in.a=4};
 CHECK(d.mid.in.a==4 && d.mid.in.b==5 && d.mid.m==2 && d.tag==1);
 struct Deep d2={.mid={.in={.a=7}}};
 CHECK(d2.mid.in.a==7 && d2.mid.in.b==0 && d2.mid.m==0 && d2.tag==0);
 int a[10]={[2 ... 4]=7,[0]=1,[9]=2,[5]=50};
 CHECK(a[0]==1 && a[1]==0 && a[2]==7 && a[3]==7 && a[4]==7 && a[5]==50 && a[6]==0 && a[9]==2);
 char s[8]={[1 ... 3]='x',[7]='z'};
 CHECK(s[0]==0 && s[1]=='x' && s[2]=='x' && s[3]=='x' && s[4]==0 && s[7]=='z');
 int b[6]={[0 ... 5]=1,[2]=99,[4 ... 5]=8};
 CHECK(b[0]==1 && b[1]==1 && b[2]==99 && b[3]==1 && b[4]==8 && b[5]==8);
 int m[3][4]={[1][2 ... 3]=9,[0][0]=5};
 CHECK(m[1][2]==9 && m[1][3]==9 && m[1][0]==0 && m[0][0]==5 && m[2][3]==0);
 struct Pt parr[5]={[1 ... 3]={10,20,30},[0]={1,2,3}};
 CHECK(parr[0].x==1 && parr[0].z==3);
 CHECK(parr[1].x==10 && parr[2].y==20 && parr[3].z==30);
 CHECK(parr[4].x==0);
 struct Pt parr2[4]={[2]={.z=9,.x=7}};
 CHECK(parr2[2].x==7 && parr2[2].y==0 && parr2[2].z==9);
 struct Holder h={.n=4,.pts={[3]={3,4,5},[1]={.y=22}}};
 CHECK(h.n==4 && h.pts[3].x==3 && h.pts[3].z==5);
 CHECK(h.pts[1].x==0 && h.pts[1].y==22 && h.pts[1].z==0);
 CHECK(h.pts[0].x==0 && h.pts[2].y==0);
 int c[]={[3 ... 5]=4,[0]=1};
 CHECK(sizeof(c)==6*sizeof(int));
 CHECK(c[0]==1 && c[1]==0 && c[3]==4 && c[4]==4 && c[5]==4);
 struct DeepMid dm[3]={[1]={.m=8,.in.a=6}};
 CHECK(dm[1].m==8 && dm[1].in.a==6 && dm[1].in.b==0);
 CHECK(dm[0].m==0 && dm[2].in.a==0);
 ex(fails);
}
