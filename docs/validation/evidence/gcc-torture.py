import argparse
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import collections, subprocess, re, os
parser = argparse.ArgumentParser(description="Replay the recorded GCC C torture jobs.")
parser.add_argument("rcc", type=Path, help="Built rcc executable")
parser.add_argument("headers", type=Path, help="rcc's bundled include directory")
parser.add_argument("suite", type=Path, help="Path to gcc/testsuite/gcc.c-torture")
parser.add_argument("output", type=Path, help="New output directory")
options = parser.parse_args()
base = options.output.resolve()
rcc = options.rcc.resolve(strict=True)
root = options.suite.resolve(strict=True)
if not (root / "execute" / "builtins" / "lib" / "main.c").is_file():
    parser.error("suite must point to a GCC gcc.c-torture directory")
os.environ["RCC_INCLUDE"] = str(options.headers.resolve(strict=True))
base.mkdir()
def run(job):
    group,p,opt=job
    dest=base/'cases'/group/opt/p.stem
    dest.mkdir(parents=True,exist_ok=True)
    args=[rcc,'-O'+opt]
    if group=='compile':
        args+=['-c']
    else:
        for flags in re.findall(r'dg-(?:options|additional-options)\s+"([^"]*)"',p.read_text(errors='replace')):
            args.extend(x for x in flags.split() if x.startswith('-std=') or x=='-lm')
    args.append(p)
    if group=='builtins':
        args += [p.with_name(p.stem+'-lib.c'),p.parent/'lib/main.c']
    out=dest/('test.o' if group=='compile' else 'test')
    args += ['-o',out]
    def call(command,t):
        return subprocess.run(command,cwd=dest,stdin=subprocess.DEVNULL,capture_output=True,timeout=t)
    try:
        c=call(args,90)
        if c.returncode or not out.is_file():
            diag=c.stderr.decode(errors='replace').replace('\t',' ').replace('\n',' ')[:300]
            return 'build-error',c.returncode,diag
        if group=='compile':return 'pass',0,''
        c=call([out],10)
        return 'nonzero' if c.returncode else 'pass',c.returncode,''
    except subprocess.TimeoutExpired as e:
        return 'timeout',124,str(e.timeout)
    except OSError as e:
        return 'runner-error',-1,str(e)
jobs=[]
for group,folder in [('execute','execute'),('compile','compile'),('ieee','execute/ieee'),('builtins','execute/builtins')]:
    for p in sorted((root/folder).glob('*.c')):
        if group=='builtins' and p.name.endswith('-lib.c'):continue
        for opt in '02':jobs.append((group,p,opt))
counts=collections.Counter()
with (base / 'torture.tsv').open('x') as f, ThreadPoolExecutor(max_workers=10) as pool:
    print('group','opt','test','category','rc','message',sep='\t',file=f)
    for (group,p,opt),(category,rc,msg) in zip(jobs,pool.map(run,jobs)):
        print(group,opt,p.name,category,rc,msg.strip() or '""',sep='\t',file=f,flush=True)
        counts[group,opt,category]+=1
for k in sorted(counts):print(*k,counts[k])
