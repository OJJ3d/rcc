#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))

/* "rm" is a register-or-memory alternative; rcc picks a register, so the
   operand must be the lvalue's value rather than its address. */
static int via_rm(int v){
 int out=-1;
 __asm__ volatile("movl %1, %0":"=r"(out):"rm"(v));
 return out;
}
static int via_rm_expr(int v){
 int out=-1;
 __asm__ volatile("movl %1, %0":"=r"(out):"rm"(v+7));
 return out;
}

/* Specific output registers tied to inputs through "0"/"1"/"2". */
static void *copy_tied(void *dest,const void *src,unsigned long n){
#if defined(__x86_64__)
 long d0,d1,d2;
 __asm__ volatile(
  "rep movsq\n\t"
  "movq %4,%%rcx\n\t"
  "rep movsb\n\t"
  : "=&c"(d0),"=&D"(d1),"=&S"(d2)
  : "0"(n>>3),"g"(n&7),"1"(dest),"2"(src)
  : "memory");
#else
 int d0,d1,d2;
 __asm__ volatile(
  "rep movsl\n\t"
  "movl %4,%%ecx\n\t"
  "rep movsb\n\t"
  : "=&c"(d0),"=&D"(d1),"=&S"(d2)
  : "0"(n>>2),"g"(n&3),"1"(dest),"2"(src)
  : "memory");
#endif
 return dest;
}

void _start(void){
 int a=1234;
 CHECK(via_rm(a)==1234);
 CHECK(via_rm(-55)==-55);
 CHECK(via_rm_expr(a)==1241);

 char src[16]="hello, world!!";
 char dst[20];
 int i;
 for(i=0;i<20;i++) dst[i]='X';
 void *rc=copy_tied(dst,src,13);
 CHECK(rc==(void*)dst);
 for(i=0;i<13;i++) CHECK(dst[i]==src[i]);
 CHECK(dst[13]=='X');
 CHECK(dst[14]=='X');

 unsigned char s2[23];
 unsigned char d2[23];
 for(i=0;i<23;i++){ s2[i]=(unsigned char)(i*3+1); d2[i]=0; }
 rc=copy_tied(d2,s2,23);
 CHECK(rc==(void*)d2);
 for(i=0;i<23;i++) CHECK(d2[i]==s2[i]);
 ex(fails);
}
