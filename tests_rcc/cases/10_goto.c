#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
void _start(void){
 int hits=0;
 goto skip;
 hits=100;
skip:
 hits+=1;
 CHECK(hits==1);
 int i=0;
loop:
 if(i>=5) goto done;
 i++;
 goto loop;
done:
 CHECK(i==5);
 int state=0;
 goto mid;
 state=1;
mid:
 state+=2;
 CHECK(state==2);
 int ok=0;
 {
  int tmp=1;
  if(tmp) goto out;
  ok=99;
 out:
  ok=tmp;
 }
 CHECK(ok==1);
 goto finish;
finish:
 CHECK(i==5);
 ex(fails);
}
