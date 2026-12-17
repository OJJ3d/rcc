#if defined(__i386__)
static void ex(int c){ __asm__ volatile("int $0x80"::"a"(1L),"b"((long)c):"memory"); __builtin_unreachable(); }
#else
static void ex(int c){ __asm__ volatile("syscall"::"a"(60L),"D"((long)c):"rcx","r11","memory"); __builtin_unreachable(); }
#endif
static int fails;
static void ck(int c){ if(c==0) fails++; }
#define CHECK(x) ck((x))
static int slen(const char *s){ int n=0; while(s[n]) n++; return n; }
static int seq(const char *a,const char *b){ int i=0; while(a[i] && a[i]==b[i]) i++; return a[i]==b[i]; }
void _start(void){
 CHECK('a'==97);
 CHECK('\n'==10);
 CHECK('\0'==0);
 CHECK('\x41'==65);
 CHECK('\101'==65);
 CHECK('ab'==24930);
 CHECK(L'a'==97);
 CHECK(L'\n'==10);
 const char *s="hel" "lo";
 CHECK(seq(s,"hello"));
 CHECK(slen(s)==5);
 const char *e="a\tb\n";
 CHECK(slen(e)==4);
 CHECK(e[1]==9);
 CHECK(e[3]==10);
 CHECK(slen("")==0);
 CHECK(L"ab"[0]==97 && L"ab"[1]==98 && L"ab"[2]==0);
 CHECK(seq("abc","abc"));
 CHECK(!seq("abc","abd"));
 CHECK(!seq("abc","abcd"));
 char buf[]="xyz";
 CHECK(buf[3]==0);
 buf[0]='X';
 CHECK(seq(buf,"Xyz"));
 CHECK(slen("a" "b" "c")==3);
 ex(fails);
}
