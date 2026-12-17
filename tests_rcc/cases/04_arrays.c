#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int sum_arr(int *a,int n){ int s=0; for(int i=0;i<n;i++) s+=a[i]; return s; }
void _start(void){
 int a[5]={1,2,3};
 CHECK(a[3]==0 && a[4]==0);
 CHECK(sum_arr(a,5)==6);
 CHECK(sizeof(a)==20);
 int *q=a; CHECK(sizeof(q)==sizeof(void*));
 int m[2][3]={{1,2,3},{4,5,6}};
 CHECK(m[1][2]==6);
 int total=0; for(int i=0;i<2;i++) for(int j=0;j<3;j++) total+=m[i][j];
 CHECK(total==21);
 int e[2][3]={1,2,3,4,5,6};
 CHECK(e[0][2]==3 && e[1][0]==4 && e[1][2]==6);
 int t[2][2][2]={{{1,2},{3,4}},{{5,6},{7,8}}};
 CHECK(t[1][0][1]==6);
 int tsum=0; for(int i=0;i<2;i++) for(int j=0;j<2;j++) for(int k=0;k<2;k++) tsum+=t[i][j][k];
 CHECK(tsum==36);
 CHECK(*(a+2)==3);
 CHECK(2[a]==3);
 char s[]="abc";
 CHECK(s[0]=='a' && s[2]=='c' && s[3]==0);
 int partial[3][2]={{1},{2}};
 CHECK(partial[0][1]==0 && partial[1][1]==0 && partial[2][0]==0);
 CHECK(a[1]==2);
 ex(fails);
}
