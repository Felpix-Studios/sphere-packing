"""Check the angular approximants and all fourth-row weights against source."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from extract import DATA,build,polys,U,X,ZERO,need,it,math
from boxes import read,edges,triples
from qbound import solve,Q
import argparse
def verify(d,goal):
    seen=set();nonnegative=0
    h=[U-X[i]**2-X[j]**2-X[k]**2+2*X[i]*X[j]*X[k] for i,j,k in triples]
    g={(i,i):U for i in range(4)}
    for x,(i,j) in zip(X,edges,strict=True):g[i,j]=g[j,i]=x
    D=sum(((-1)**sum(p[i]>p[j] for i,j in edges)*math.prod(g[i,p[i]] for i in range(4))
        for p in it.permutations(range(4))),ZERO)
    weights={1:U,2:D}
    for k in range(1,5):
        weights[8+k]=sum((math.prod(t) for t in it.combinations(h,k)),ZERO)
    for f in sorted(DATA.glob('poly_4_sos4_*.txt')):
        j,r=map(int,f.stem.split('_')[-2:])
        need(1<=j<=12 and 1<=r<=5 and (j,r) not in seen,'group')
        b=DATA/f'dense_sos4_{j}_{r}.txt';z=DATA/f'transform_sos4_{j}_{r}.txt'
        if not b.exists():continue
        need(z.exists(),'transform')
        seen.add((j,r))
        if 3<=j<=8:continue
        for v in polys(f)[0]:
            c=v.leading_coefficient()/weights[j].leading_coefficient()
            need(c>0 and c*weights[j]==v,'principal minors')
            nonnegative+=1
    need(len(seen)==50,'fourth order inventory')
    print('VERIFIED',len(seen),'active SOS blocks and',nonnegative,'nonangular weights')
    for j in range(1,7):
        need({k for i,k in seen if i==j+2}==set(range(1+(j>3),6)),'angular inventory')
        expected=build(j)
        need(read(d,j)==expected,'source mismatch')
        print('VERIFIED angular block',j,flush=True)
    solve(d,goal)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path)
    ap.add_argument('--goal',default='1/1600')
    opt=ap.parse_args()
    verify(opt.source,Q(opt.goal))
