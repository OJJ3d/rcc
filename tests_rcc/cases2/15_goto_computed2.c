static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
struct Lab{void *p;};
void _start(void){
 /* Forward computed-goto state machine. */
 {
  int seq=0; int val=0;
  void *tab[]={&&s1,&&s2,&&s3,&&send};
  int step=0;
dispatch:
  goto *tab[step];
s1:
  seq=seq*10+1; val+=100; step=1; goto dispatch;
s2:
  seq=seq*10+2; val+=20; step=2; goto dispatch;
s3:
  seq=seq*10+3; val+=3; step=3; goto dispatch;
send:
  CHECK(seq==123);
  CHECK(val==123);
 }
 /* Runtime-mutated label pointer variable. */
 {
  int hits=0;
  void *t=&&first;
  goto *t;
first:
  hits+=1; t=&&second; goto *t;
second:
  hits+=10; t=&&third; goto *t;
third:
  hits+=100;
  CHECK(hits==111);
 }
 /* Labels stored in a struct array, dispatched by index. */
 {
  struct Lab labs[3];
  labs[0].p=&&a0; labs[1].p=&&a1; labs[2].p=&&a2;
  int total=0; int idx=0;
again:
  goto *labs[idx].p;
a0:
  total+=1; idx=1; goto again;
a1:
  total+=10; idx=2; goto again;
a2:
  total+=100;
  CHECK(total==111);
 }
 /* goto forward into the interior of a block, past statements whose
    variables were already initialized before the jump. */
 {
  int acc=0;
  {
   int a=10; int b=32;
   goto mid;
   acc=999;
  mid:
   acc=a+b;
  }
  CHECK(acc==42);
 }
 /* goto backward into a block from outside it. */
 {
  int count=0;
  int iter=0;
  goto enter;
loopbody:
  iter++;
  if(iter<3) goto enter;
  goto done;
  {
  enter:
   count+=10;
   goto loopbody;
  }
done:
  CHECK(count==30 && iter==3);
 }
 /* goto out of nested blocks and loops. */
 {
  int sum=0;
  goto outer;
  {
   int x=1;
   sum+=x;
   {
    int y=2;
    sum+=y;
   }
  }
outer:
  sum+=40;
  CHECK(sum==40);
  int total=0;
  for(int i=0;i<10;i++){
   for(int j=0;j<10;j++){
    if(i==2 && j==3) goto escape;
    total++;
   }
  }
escape:
  CHECK(total==23);
 }
 /* computed goto loop counting characters class by class */
 {
  const char *s="ab1c2";
  void *tab[]={&&isalpha_l,&&isdigit_l,&&other_l,&&fin_l};
  int letters=0; int digits=0; int others=0; int idx=0;
scan:
  goto *tab[idx];
isalpha_l:
  letters++; idx=0; goto advance;
isdigit_l:
  digits++; idx=1; goto advance;
other_l:
  others++; idx=2; goto advance;
fin_l:
  CHECK(letters==3 && digits==2 && others==0);
  goto after_scan;
advance:
  s++;
  if(!*s){ idx=3; }
  else if(*s>='0' && *s<='9'){ idx=1; }
  else if((*s>='a' && *s<='z') || (*s>='A' && *s<='Z')){ idx=0; }
  else { idx=2; }
  goto scan;
after_scan:
  letters+=0;
 }
 ex(fails);
}
