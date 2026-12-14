"""Fresh author replay of the strict Half B certificate. Run with a new output directory.
No input from a solver, log, executable or prior enclosure is consumed.
"""
from pathlib import Path
import sys,subprocess,tempfile
from copy import deepcopy
from compile_check import W,scalar,frame,cheb,griddata
import bridge
import allowance as al
from allowance import Q,ctx,need,tell,r,read,index
from audit_marked import neg
from audit_whole import coefficients
from audit_products import tilt

def inputs(out):
    # Mandatory regeneration of all frame polynomials from their source.
    import verify as core
    exe=scalar(out)
    frame(out);cheb(out)
    need(core.__file__==str(W/'quartet/verify.py') and r.k is core.k and r.sos is core.sos,'frame module')
    core.HERE=r.k.A=r.sos.A=out
    r.k.PS=core.generate(out)
    a,b,stamp=r.k.ps()
    need(a==2029052025 and len(b)==490 and stamp=='7f96b1995a80450ef7b3ffaa3a63209392b3df145253e5acce74d6206e498f5d','P inventory')
    tell('PASS regenerated 490 frame polynomials',stamp)
    return exe

def rejects():
    data=read(index('s2tdl2')/'direct.json')
    k=0
    for val in (True,.25,1,0):
        k+=neg(lambda:al.read_lower(dict(data,factor=val)))
    for v in [1.25,False,0,-1]:
        f=deepcopy(data);f['whole']['lower']['gram']['count'][0]=v
        k+=neg(lambda:al.checkgrams(f['whole']['lower'],al.winv(7,6)))
    f=deepcopy(data);f['whole']['lower']['gram']['U12'].pop()
    k+=neg(lambda:al.checkgrams(f['whole']['lower'],al.winv(7,6)))
    f=deepcopy(data);f['whole']['lower']['gram'].pop('TC0_0')
    k+=neg(lambda:al.checkgrams(f['whole']['lower'],al.winv(7,6)))
    f=read(index('s2al4')/'low.json')
    for key,val in [('F3',-1),('U10',True),('SX',2.1)]:
        z=deepcopy(f);z['gram'][key][0]=val
        k+=neg(lambda:al.grams(z))
    k+=neg(lambda:r.k.unique([('duplicate',1),('duplicate',2)]))
    need(k==14,'rejections')
    tell('PASS 14 direct and marked rejection checks')
    coefficients();tilt();al.controls()

def budgets(first,second,rest):
    need(tuple(map(len,(first,second,rest)))==(7,7,12),'input widths')
    return 'D4-BOUNDS-v1 224\n'+''.join(s+' '+' '.join(map(str,v))+'\n' for s,v in [('I',first),('II',second),('mass',rest)])
def assemble(exe,out,first,second,rest):
    data=budgets(first,second,rest);chain=griddata()
    c,b=out/'chain.txt',out/'budgets.txt'
    c.write_text(chain);b.write_text(data)
    k=0
    with tempfile.TemporaryDirectory(dir=out) as d:
        x=Path(d)/'grid';y=Path(d)/'numbers'
        def bad(g,v,why):
            nonlocal k
            x.write_text(g);y.write_text(v)
            p=subprocess.run([exe,x,y],capture_output=True,text=True)
            need(p.returncode==1 and p.stderr.startswith('REJECT ') and why in p.stderr,(why,p.stdout,p.stderr))
            k+=1
        for key,value in [('16640000','16640001'),('16642000','16641999'),('21760000','21759999'),('16644000 1','16644000 2')]:
            bad(chain.replace(key,value,1),data,'gap')
        bad(chain.replace('16640000','16640000.0',1),data,'integer')
        bad(chain+'1\n',data,'trailing')
        bad(chain,data.replace('224','223',1),'budget header')
        bad(chain,data+'0\n','trailing')
        for j,t,why in [(0,'0.25','rational digits'),(1,-1,'cost sign'),(3,'1/72','absorption'),(6,1,'dispersion contradiction'),
                       (7,1,'signed completion'),(0,'1/0','denominator'),(1,'2/8','noncanonical rational'),(10,1000000,'dispersion contradiction')]:
            v=list(rest);v[j]=t
            bad(chain,budgets(first,second,v),why)
        for j,t in [(3,'1/1000000'),(5,'1/1000000')]:
            v=list(rest);v[j]=t
            bad(chain,budgets(first,second,v),'uniform cost')
        for j,t,why in [(0,1,'marked parameters'),(3,0,'marked parameters'),(4,0,'price'),(5,1,'price'),(6,-1,'price')]:
            v=list(first);v[j]=t
            bad(chain,budgets(v,second,rest),why)
    need(k==23,'compiler control count')
    tell('PASS',k,'strict compiled rejection controls')
    p=subprocess.run([exe,c,b],text=True,capture_output=True)
    need(p.returncode==0 and not p.stderr and
         'PASS_STRICT_CELLS precision=224 cells=5120000 shared=5119999 bottom=160000 start=52/25 end=68/25 rim_jump=0' in p.stdout
         and p.stdout.endswith('PASS_ASSEMBLY requires=polynomial_replays_and_written_lemmas\n'),(p.returncode,p.stdout,p.stderr))
    print(p.stdout,end='',flush=True)

def main(out):
    need(sys.flags.optimize==0 and __debug__,'assertions')
    ctx.threads=1;ctx.prec=224
    out=Path(out).resolve();out.mkdir(exist_ok=True)
    exe=inputs(out)
    rejects()
    first,second=bridge.check(out)
    mass,extras=al.evaluate(out,'s2tdl2','s2tdq2',Q(3,100000),Q(1,1000000))
    need(ctx.prec==224,'precision changed')
    assemble(exe,out,first,second,mass+extras)
    tell('PASS_HALF_B dimension=4 covers=local precision=224 certificates=3 strict=23999999/1000000')
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('usage: verify_half_b.py NEW_DIRECTORY')
    main(sys.argv[1])
