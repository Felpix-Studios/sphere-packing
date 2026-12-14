"""Direct full support certificate. All radial charges use the original weight."""
from wholecheck import *
class Reweighted:
    inventory=staticmethod(winv)
    def __init__(self,tilt):
        need(type(tilt) is int and tilt in (1,3),'tilt')
        self.tilt=tilt
        self.target=Q(0) # No signed pair transfer.
    def pair(self,i,j,G):return Q(0)
    allowance=staticmethod(allowance)

def read_lower(document):
    need(type(document) is dict and set(document)=={'kind','factor','whole'} and document['kind']=='direct-v1','schema')
    m=Reweighted(document['factor'])
    p=document['whole']
    need(p['lower']['v']==[] and p['degree']==6 and m.tilt==3,'unexpected price')
    return m,p

def direct(doc,z,face,bt):
    m,p=read_lower(doc)
    A=[]
    fixed,E,beta=lower(z,face,p,bt,True,m,A)
    need(A[-1]==0 and len(A)==7 and E==A[0]+78*A[1]+288*A[2]+Q(2304,22)*A[4] and beta==72*A[3]+Q(288,22)*A[5],'budget')
    return fixed,E,beta,A

def replay(doc,folder,bt,bound):
    face=read(folder/'face.json');z=read(folder/'Z.json')
    fixed,E,beta,A=direct(doc,z,face,bt)
    idx=read(folder/'summary.json')['index']
    need(type(idx) is int and 0<=idx<=9,'index')
    dg=r.sos.read_pack(folder/f'S4-{idx}.json.zst')
    r.BASIS=Q(7,8)
    _,e4=r.measure(r.assemble(fixed,dg,CAP),CAP)
    A.insert(6,e4)
    total=(E+13824*e4)/(1-beta)
    need(total<bound<=Q(578,1000),('direct',float(total),float(bound)))
    tell('PASS direct dispersion',float(total),'below',str(bound),'224 bits')
    return A

def run(a):
    ctx.prec=224;ctx.threads=1
    bt=Q(str(a.triple))
    if a.cmd=='build':
        import axquad
        c,_=axquad.load(a.job)
        need(not (c.left or c.extra or c.grade or c.limit) and c.tilt==3 and c.unit==6 and c.tag==3,'model')
        doc={'kind':'direct-v1','factor':3,'whole':pack(a.job,c.count-220,6)}
        with (a.out/'direct.json').open('x') as f:json.dump(doc,f,separators=(',',':'));f.write('\n')
        direct(read(a.out/'direct.json'),r.k.payload(a.job),r.pack_face(a.job),bt)
    else:
        replay(read(index(a.lower)/'direct.json'),index(a.quartet),bt,Q(str(a.bound)))
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out',type=Path)
    sub=ap.add_subparsers(required=True,dest='cmd')
    t=sub.add_parser('build');t.add_argument('job')
    t=sub.add_parser('replay');t.add_argument('lower');t.add_argument('quartet');t.add_argument('bound',type=Fraction)
    for t in sub.choices.values():t.add_argument('--triple',type=Fraction,default=Fraction(3,100000))
    run(ap.parse_args())
