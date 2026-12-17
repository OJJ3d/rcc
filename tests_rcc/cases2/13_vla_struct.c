static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Pt{int x; int y;};
struct C1{char c;};
static int sum_pts(int n,struct Pt v[n]){
 int s=0;
 for(int i=0;i<n;i++) s+=v[i].x+v[i].y;
 return s;
}
static int sum_grid(int rows,int cols,struct Pt v[rows][cols]){
 int s=0;
 for(int i=0;i<rows;i++) for(int j=0;j<cols;j++) s+=v[i][j].x;
 return s;
}
void _start(void){
 int n=5;
 struct Pt v[n];
 for(int i=0;i<n;i++){ v[i].x=i*10; v[i].y=i; }
 CHECK(sizeof(v)==5*sizeof(struct Pt));
 CHECK(sizeof(v)==40);
 CHECK(v[0].x==0 && v[3].x==30 && v[4].y==4);
 CHECK(sum_pts(n,v)==110);
 {
  int n2=3;
  struct Pt w[n2];
  w[0].x=0; w[0].y=0; w[1].x=0; w[1].y=0;
  w[2].x=99; w[2].y=1;
  CHECK(sizeof(w)==24);
  CHECK(sum_pts(n2,w)==100);
 }
 int rows=2; int cols=4;
 struct Pt g[rows][cols];
 for(int i=0;i<rows;i++) for(int j=0;j<cols;j++){ g[i][j].x=i*100+j; g[i][j].y=1; }
 CHECK(sizeof(g)==2*4*sizeof(struct Pt));
 CHECK(g[1][3].x==103);
 CHECK(sum_grid(rows,cols,g)==412);
 int dyn=2;
 struct Pt arr[dyn+3];
 arr[4].x=44; arr[4].y=44;
 CHECK(sizeof(arr)==5*sizeof(struct Pt));
 CHECK(arr[4].x+arr[4].y==88);
 int total=0;
 for(int iter=0;iter<3;iter++){
  int m=iter+2;
  struct Pt t[m];
  for(int i=0;i<m;i++){ t[i].x=i+1; t[i].y=i+1; }
  total+=t[m-1].x;
 }
 CHECK(total==2+3+4);
 int cn=7;
 struct C1 cv[cn];
 for(int i=0;i<cn;i++) cv[i].c=(char)('a'+i);
 CHECK(sizeof(cv)==7);
 CHECK(cv[6].c=='g' && cv[0].c=='a');
 struct Pt *pv=v;
 CHECK(pv[2].x==20);
 int nn=1;
 struct Pt one[nn];
 one[0].x=5; one[0].y=6;
 CHECK(sizeof(one)==8 && one[0].x+one[0].y==11);
 ex(fails);
}
