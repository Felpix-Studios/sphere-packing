"""Verify the matching conclusion using published p2,p3 and a separately proved p4 bound."""
from charge import X,Q,expand,A,need,unique,json
from pathlib import Path
import argparse,itertools,subprocess,sys
def replay(payload,threads,eta):
    f,err,a,q,w,c=expand(payload)
    need(c==Q(20001,40000) and eta>err and 1<=threads<=8,'parameters')
    # The total angular excess is at most 9 sigma/4. Each edge is in 231 quartets.
    deficit=(Q(9,40000)*(1+a*Q(231,1600))+92*eta)/q
    need(deficit<1 and deficit/w<=Q(1,100) and 2*(1-1/w)**2-1>c,'budget')
    print('alpha',a,'q',q,'w',w,'eta',eta,'deficit',deficit,flush=True)
    breaks=[Q(-1),1/w-1,Q(1,2),c]
    order=[tuple(reversed(t)) for t in itertools.combinations_with_replacement(range(3),3)]
    n=max(map(int,f.degrees()))+1
    need(3<=n<=33 and len(order)==10,'dimensions')
    tokens=[str(threads),str(n),str(len(order))]
    for box in order:
        T=f+err-eta
        for t,i in zip(X,box,strict=True):
            tokens.extend([str(breaks[i]),str(breaks[i+1])])
            if i==0:T-=q*(1-w*(1+t))
            if i==2:T-=t-Q(1,2)
        need(max(map(int,T.degrees()))<n,'degree')
        m=T.to_dict()
        tokens.extend(str(m.get(v,0)) for v in itertools.product(range(n),repeat=3))
    r=subprocess.run([A/'strict'],input=' '.join(tokens)+'\n',capture_output=True,text=True)
    print(r.stdout,end='');print(r.stderr,end='',file=sys.stderr)
    need(r.returncode==0 and not r.stderr,'Arb verifier')
    lines=r.stdout.splitlines()
    need(len(lines)==11 and lines[-1].startswith('PASS_ARB '),'receipt')
    _,b,nodes,cert=lines[-1].split()[:4]
    need(lines[-1].split()[4:]==['224'] and int(b)==10,'coverage')
    count=good=0
    for i,s in enumerate(lines[:10]):
        fields=s.split()
        need(fields[:2]==['root',str(i)] and len(fields)==8,'index')
        z={k:int(v) for k,v in [a.split('=') for a in fields[2:]]}
        need(z['nodes']==2*(z['cert']+z['pruned'])-1 and z['arb']>=z['cert'] and z['double']==0 and min(z.values())>=0,'tree')
        count+=z['nodes'];good+=z['cert']
    need(count==int(nodes) and good==int(cert)>0,'totals')
    print('VERIFIED opposite charge at sigma<=1/10000 using quartet bound 1/1600')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('file',type=Path)
    ap.add_argument('--threads',type=int,default=3)
    ap.add_argument('--eta',default='1/800000')
    o=ap.parse_args()
    replay(json.loads(o.file.read_text(),object_pairs_hook=unique),o.threads,Q(o.eta))
