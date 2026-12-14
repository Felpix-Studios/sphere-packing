"""Fresh single-worker verification of the four star groups. Invoked by verify/check.py."""
from pathlib import Path
import sys, os, re, json, time, subprocess as sp, shlex, hashlib, runpy
HERE=Path(__file__).resolve().parent
A=HERE.parent
D=A.parent
ROOT=D.parent
W=D/'sharp-count'
J=W/'jobs'
M=D/'marchal-cells'
Z=M/'cpp/b24/zonal'
V=M/'cpp/verify3'
Q=W/'quartet'
L=W/'perturb'
P=Path(sys.executable)
ARGS=[str(P),'-B']
def need(q,s):
    if not q:raise ValueError(s)
def digest(f):
    with f.open('rb') as a:return hashlib.file_digest(a,'sha256').hexdigest()
def launch(cmd,timeout=1200):
    cmd=list(map(str,cmd))
    start=time.monotonic()
    print('RUN',shlex.join(cmd),flush=True)
    p=sp.run(cmd,capture_output=True,text=True,timeout=timeout)
    print(p.stdout,end='',flush=True)
    if p.stderr:print(p.stderr,end='',file=sys.stderr,flush=True)
    need(p.returncode==0 and not p.stderr,(cmd,p.returncode,p.stderr[-500:]))
    return {'cmd':cmd,'stdout':p.stdout,'exit':p.returncode,'seconds':time.monotonic()-start}
def require_receipt(a,footer,events=()):
    s=a['stdout']
    need(type(a['exit'])==int and a['exit']==0 and s.endswith('\n'),'child wait or newline')
    lines=s.splitlines()
    need(lines[-1]==footer and lines.count(footer)==1,'footer '+footer)
    for marker,n in events:
        # The standalone C++ transcript prefixes progress by CPU seconds.
        need(sum(re.sub(r'^[0-9]+(?:\.[0-9]+)?(?:e[+-]?[0-9]+)? ', '', line).startswith(marker)
                 for line in lines)==n,'marker '+marker)
def change(src,old,new):
    need(src.count(old)==1,'path substitution '+old)
    return src.replace(old,new)
def targeted(file,programs):
    # Read existing source. The only changes are isolated paths, worker count,
    # and removing one library flag already emitted by pkg-config.
    t=file.read_text()
    for old,new in programs:
        t=change(t,old,new)
    print('USING',file.name,hashlib.sha256(t.encode()).hexdigest(),flush=True)
    sys.argv[0]=str(file)
    exec(compile(t,str(file),'exec'),dict(__file__=str(file),__name__='__main__'))
def child(name,out,args):
    need(sys.flags.isolated==1 and out.parent==J and (out/'tmp').is_dir(),'child environment')
    sys.argv=[name,*args]
    if name=='archive':
        sys.argv=[name,str(out),'identities']
        targeted(A/'archive/build.py',[("*shlex.split(options),'-lgmpxx','-lgmp'",
                  "*dict.fromkeys([*shlex.split(options),'-lgmpxx','-lgmp'])")])
        return
    if name in ('verify','independent','controls'):
        sys.path.insert(0,str(Q))
        import verify
        need(Path(verify.__file__)==Q/'verify.py','middle module')
        verify.HERE=verify.k.A=verify.sos.A=out
        if name=='verify':verify.main()
        else:runpy.run_path(str(Q/(name+'.py')),run_name='__main__')
        return
    sys.path.insert(0,str(L))
    suffix=[("A/'strict'",repr(str(out/'strict')))]
    if name=='pair':
        for task,exe in [('proof','charge'),('independent','alternative')]:
            suffix.append(("sys.executable,A/'"+task+".py',source",
                "sys.executable,'-I','-B',"+repr(str(HERE/'local.py'))+",'--child','"+exe+"',"+repr(str(out))+",source"))
        suffix.append(("'--threads','3'","'--threads','1'"))
        targeted(L/'replay.py',suffix)
    elif name=='charge':targeted(L/'proof.py',suffix)
    elif name=='alternative':
        targeted(L/'independent.py',[("A.parent/'affine/sign'",repr(str(out/'sign')))])
    else:raise ValueError('unexpected child')
def main(part,out):
    need(Path.cwd()==ROOT and Path(sys.executable).resolve()==P.resolve() and __debug__ and
         out.parent==J and (out/'tmp').is_dir() and os.environ.get('OMP_NUM_THREADS')=='1' and
         Path(os.environ['TMPDIR']).resolve()==out/'tmp','expected an isolated one-worker workspace')
    need(part in ['geometry','kissing','low','joint'],'unknown checker')
    # Negative and nonintegral controls on the result consumer.
    good=dict(exit=0,stdout='ROW 1\nEND\n')
    require_receipt(good,'END',[('ROW',1)])
    for bad in [dict(good,exit=0.0),dict(good,exit=False),dict(good,exit=1),dict(good,stdout='END\n'),
                dict(good,stdout='ROW 1\nEND'),dict(good,stdout='ROW 1\nROW 2\nEND\n')]:
        try:require_receipt(bad,'END',[('ROW',1)])
        except (IndexError,ValueError):continue
        raise ValueError('invalid control accepted')
    print('PASS_LOCAL_CONTROLS 6',flush=True)
    log=[]
    def record(a):
        log.append(a)
        f=out/('event-%02d.json'%len(log))
        with f.with_suffix('.part').open('x') as s:
            json.dump(a,s,indent=2)
        f.with_suffix('.part').rename(f)
    def test(cmd,footer,markers=()):
        a=launch([*ARGS,*cmd]);require_receipt(a,footer,markers);record(a)
    def unit(which,footer,markers=()):
        test(['-I',HERE/'local.py','--child',which,out],footer,markers)
    def build(name,src):
        ld=shlex.split(sp.check_output(['pkg-config','--cflags','--libs','flint'],text=True))
        exe=out/name
        need(not exe.exists(),'fresh build')
        ld=list(dict.fromkeys([*ld,'-lmpfr','-lgmpxx','-lgmp']))
        a=launch(['/usr/bin/clang++','-std=c++20','-O3','-Wno-deprecated-literal-operator','-fno-fast-math','-ffp-contract=off',
                  *src,*ld,'-o',exe],120)
        a.update(binary=digest(exe));record(a)
    if part=='geometry':
        a=launch([*ARGS,M/'certify_levels_123.py'])
        footer=a['stdout'].splitlines()[-1]
        need(re.fullmatch(r'ALL LEVELS 1-3 CERTIFIED IN 224-BIT ARB in [0-9.]+s!!',footer),'lower levels')
        require_receipt(a,footer,[('[LEVEL 1 PASS]',1),('[LEVEL 2 PASS] (p=3)',1),('[LEVEL 3 PASS] (p=3)',1)])
        record(a)
        test([A/'prooftext/lower.py'],'PASS exact cubic weight lower-level signs, 12 sample identities, 4 negative controls')
        test([W/'team/ashell/cap.py'],'PASS STURM CAP AND EVEN FACTORS')
        test([A/'short.py'],'PASS SHORT mass=24 D=0.003,0.08,0.16 sigma<0.00084 h>0.027 controls=7')
        test([W/'team/apair/tangent.py'],'PASS AMBIENT TANGENT')
        test([A/'physical.py',out],'PASS_REAL_STARS two=48 sites PPQ=13248 PQQ=13248 contacts=4 equality=24 rim=24')
    elif part=='kissing':
        unit('archive',
             'PASS_EXACT_UNIONS k=0..4 ordered=1,3,9,12,6 PD=127 frames=490 SOS=2,15,50 degree=16 quartet=74613')
    elif part=='low':
        build('strict',['-I'+str(V),L/'strict.cpp',V/'kernel/bern3.cpp'])
        build('sign',[W/'affine/sign.cpp'])
        unit('pair','PASS 24-site perturbation, conditional on published identities and written geometry',
              [('PASS_ARB 10 ',1),('VERIFIED angular block ',6),('VERIFIED p4 1/1600 ',1),
               ('VERIFIED independent opposite charge 10',1),('VERIFIED constants.',1)])
        build('cheb',[Q/'cheb.cpp'])
        build('ps14',[Z/'src/ps.cpp',Z/'tools/b24_ps.cpp'])
        unit('verify','PASS MIDDLE_24 1/10000 3/250 224 Z=60 S4=58 lower=30 outer=14')
        unit('independent','PASS EXACT RAW FEATURES AND 25 ORDERED UNION TESTS')
        unit('controls','PASS QUARTET CONTROLS')
    else:
        first=out/'expansion';second=out/'cross-check'
        test([W/'step2/verify_half_b.py',first],
             'PASS_HALF_B dimension=4 covers=local precision=224 certificates=3 strict=23999999/1000000',
             [('PASS_STRICT_CELLS precision=224 cells=5120000 ',1),('DISPERSION mass24=',1)])
        test([W/'step2/verify_cpp.py',second,first],
             'PASS_HALF_B_CPP dimension=4 covers=local precision=224 grams=1013 coefficients=223839 cells=5120000 strict=23999999/1000000',
             [('PASS_STRICT_CELLS precision=224 cells=5120000 ',1),('PASS_EXACT_MARK ',2),('PASS_EXACT_MASS ',1)])
    expected={'geometry':6,'kissing':1,'low':8,'joint':2}
    need(len(log)==expected[part],'event count')
    digests=[]
    for i,entry in enumerate(log,1):
        f=out/('event-%02d.json'%i)
        need(json.loads(f.read_text())==entry,'child receipt changed')
        digests.append(digest(f))
    receipt=out/'local.json'
    with (out/'local.part').open('x') as f:
        json.dump(dict(mode=part,source=digest(Path(__file__)),events=digests),f,indent=2)
    (out/'local.part').rename(receipt)
    print('PASS_LOCAL_REPEAT',part,len(log),digest(receipt),flush=True)
if __name__=='__main__':
    if len(sys.argv)>=4 and sys.argv[1]=='--child':child(sys.argv[2],Path(sys.argv[3]).resolve(),sys.argv[4:])
    else:
        need(len(sys.argv)==3,'expected PART OUT')
        main(sys.argv[1],Path(sys.argv[2]).resolve())
