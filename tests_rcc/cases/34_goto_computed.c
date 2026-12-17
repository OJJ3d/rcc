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
 void *tab[]={&&la,&&lb};
 goto *tab[1];
la:
 hits+=1;
 goto done;
lb:
 hits+=10;
 goto done;
done:
 CHECK(hits==10);
 int total=0;
 int idx=0;
 void *tab2[]={&&bump1,&&bump10};
dispatch:
 goto *tab2[idx];
bump1:
 total+=1;
 goto after;
bump10:
 total+=10;
 goto after;
after:
 idx++;
 if(idx<2) goto dispatch;
 CHECK(total==11);
 ex(fails);
}
