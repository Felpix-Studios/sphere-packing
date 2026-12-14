"""End-to-end rational check of the middle interval of D4 Half A at 24 sites.

Run from the repository root after make -C .../quartet build.
Only the input certificates in the five listed files are needed.
"""
from fractions import Fraction as Q
from pathlib import Path
from flint import ctx,fmpq,arb
import argparse,tempfile,subprocess,sys,hashlib,re,json
HERE=Path(__file__).resolve().parent
W=HERE.parent
sys.path[:0]=[str(HERE),str(W/'team'/'flags'),str(W/'team'/'holes')]
import kernel as k, residual as R, sos, box, exterior
import replay as second
from kernel import need,tell
INPUTS=dict(z=W/'jobs/zk2/Z.json',lower=W/'team/flags/box.json',external=W/'team/holes/s3joint.json',
            face=W/'jobs/qr2/face.json',quartet=W/'jobs/improve4/S4-5.json.zst')
def enclose(x):
    return arb(fmpq(x.numerator,x.denominator))
def generate(directory):
    out=directory/'P'
    need(not out.exists(),'fresh P table required')
    v=subprocess.run([HERE/'ps14','--d1','14','--out',out],text=True,capture_output=True)
    need(v.returncode==0 and re.fullmatch(r'COMPLETE b24_ps d1=14 files=490 seconds=[0-9.e+-]+ peak_rss_mb=[0-9.e+-]+\s*',v.stdout),'P table '+v.stdout[:220]+' '+v.stderr[:220])
    want={f'P_{l}_{m}_{i}_{j}.txt' for _,(l,m,keys,_) in k.layout().items() for i in keys for j in keys if i>=j}
    need(len(want)==490 and {x.name for x in out.iterdir()}==want|{'MANIFEST.txt'},'regenerated P names')
    lines=(out/'MANIFEST.txt').read_text().splitlines()
    need(lines[0]=='# b24_ps manifest: n=4 t=2 d1=14 symmetry_check=1' and len(lines)==63 and lines[-1].startswith('# done files=490 '),'P manifest')
    need(sum(int(line.split()[2]) for line in lines[2:-1])==490,'P count')
    stats=v.stderr.splitlines()
    need(len(stats)==60,'diagnostic lines')
    for line,log in zip(lines[2:-1],stats,strict=True):
        i,j,n,w,_,t,d=line.split()
        prefix=f'lambda=({i},{j}) pairs={n} terms={t} max9={w} t={d}s rss='
        need(log.startswith(prefix) and re.fullmatch('[0-9]+MB',log[len(prefix):]),'P progress')
    tell(v.stdout.strip())
    return out
def certify(paths,base):
    need(sys.flags.optimize==0 and set(paths)==set(INPUTS),'usage')
    ctx.prec=224
    for key,p in paths.items():
        tell('input',key,p.name,hashlib.sha256(p.read_bytes()).hexdigest())
    # The global choice only changes the source directory. Every row is
    # reconstructed and consumed in this run.
    k.PS=generate(base)
    face=k.read(paths['face'])
    fixed,K23=R.fixed(k.read(paths['z']),face,R.CAP)
    need(len(K23['K2'])==17 and len(K23['K3'])==966,'K2/K3 receipt')
    ext=k.read(paths['external'])
    need(ext['degree']==14,'exterior degree')
    mu,G=exterior.verify(ext)
    need((mu,G)==second.second(ext) and len(mu)==5 and min(mu)>0 and G>4,'exterior price')
    second.radial()
    tell('exterior gain',G,'above 4, same five harmonic weights')
    need(box.m.CAP==R.CAP==fmpq(503,1000) and box.m.MID==fmpq(1,2) and box.m.LOW==-1,'shared intervals')
    L,e2,e3=box.verify(k.read(paths['lower']),K23,mu,face=face,verbose=True)
    need(all(type(x) is Q for x in (L,e2,e3)) and min(e2,e3)>=0 and len(box.m.SIZES)==30,'lower-arity return values')
    doc=sos.read_pack(paths['quartet'])
    P=R.assemble(fixed,doc,R.CAP)
    need(P[0].total_degree()==16 and len(P[0])==74613,'S4 expansion receipt')
    _,limit=R.measure(P,R.CAP)
    e4=Q(int(limit.p),int(limit.q))
    need(0<=e4<Q(1,10**10),'quartet coefficient bound')
    cost=-L+276*e2+92*e3+10626*e4
    need(ctx.prec==224 and cost<Q(407,10**6)<Q(3,5000),'energy budget')
    need(enclose(G)>4 and enclose(cost)<enclose(Q(407,10**6)) and enclose(Q(3,5000)-cost)>enclose(Q(193,10**6)),'Arb comparison')
    for tag,x in [('L',L),('e2',e2),('e3',e3),('e4',e4),('upper cost',cost),('separation',Q(3,5000)-cost)]:
        tell(tag,enclose(x).str(28))
    return cost
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quartet',type=Path,default=INPUTS['quartet'],help='alternate complete rational quartet payload')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='d4-24-') as d:
        certify(dict(INPUTS,quartet=args.quartet),Path(d))
    tell('PASS MIDDLE_24 1/10000 3/250 224 Z=60 S4=58 lower=30 outer=14')
if __name__=='__main__':main()
