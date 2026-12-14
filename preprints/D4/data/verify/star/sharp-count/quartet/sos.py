"""Rational sum-of-squares witnesses, with explicit permutation averaging."""
from kernel import Path,A,W,json,unique,need,tell,sympack,unpack,subprocess,itertools,math,C,sys,time
from compression import zstd
HSHIFT=192
USHIFT=56
TYPES=('triv','sign','two','std','stdsign')
COPIES=(1,1,2,3,3)
SHAPES={8:(195,103,292,395,312),7:(120,57,171,228,171),6:(72,29,95,124,87),5:(40,13,50,63,40),4:(22,5,24,29,16),3:(11,2,10,12,5),2:(5,0,4,4,1)}
GROUPS={'one':8,'det4':6,**{f'es{i}':8-i for i in range(1,7)},**{f'em{i}':(16-3*i)//2 for i in range(1,5)}}
EDGES=list(itertools.combinations(range(4),2))
ACTIONS=tuple(tuple(EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES) for p in itertools.permutations(range(4)))
def orbit(e):
    return {tuple(e[i] for i in p) for p in ACTIONS}
def inventory():
    return {f'sos4_{key}_{tag}':(d,n,m) for key,d in GROUPS.items() for tag,n,m in zip(TYPES,SHAPES[d],COPIES,strict=True) if n}
def write_pack(path,doc):
    with zstd.open(path,'wt',level=5) as f:json.dump(doc,f,separators=(',',':'));f.write('\n')
def read_pack(path):
    with zstd.open(path,'rt') as f:
        s=f.read(90000000)
        need(len(s)<90000000,'S4 package budget')
        return json.loads(s,object_pairs_hook=unique)
def basis():
    # Search interface only. Arbitrary rational polynomials of the right
    # degree are allowed in the proof.
    sys.path.insert(0,str(W/'faces'))
    from faces import Y
    B=Y.SymBasis(Y.s4_group(),8)
    out={}
    for key,expected in zip(TYPES,COPIES,strict=True):
        deg,mats=B.coef_matrices(key)
        need(len(mats)==expected,'orbit dimension')
        out[key]=[]
        for mat in mats:
            mat=mat.tocsc()
            rows=[]
            for col,e in enumerate(B.mons):
                items=[]
                for i in range(mat.indptr[col],mat.indptr[col+1]):
                    v=round(float(mat.data[i])*(1<<USHIFT))
                    if v:items.append([int(mat.indices[i]),v])
                if items:rows.append([list(e),items])
            out[key].append(rows)
        for d,ns in SHAPES.items():
            n=ns[TYPES.index(key)]
            need(sum(deg<=d)==n and all(deg[:n]<=d),'order')
    return out
def packet(X,table):
    inv=inventory()
    need(set(k for k in X if k.startswith('sos4_'))==set(inv),'candidate block names')
    grams={k:sympack(X[k],HSHIFT) for k in inv}
    return dict(kind='S4-v1',scale=HSHIFT,bscale=USHIFT,basis=table,grams=grams)
def validate(doc):
    need(set(doc)=={'kind','scale','bscale','basis','grams'} and doc['kind']=='S4-v1','S4 schema')
    for k,v in [('scale',HSHIFT),('bscale',USHIFT)]:
        need(type(doc[k]) is int and doc[k]==v,'scale')
    need(type(doc['grams']) is dict and set(doc['grams'])==set(inventory()),'Gram names')
    need(type(doc['basis']) is dict and set(doc['basis'])==set(TYPES),'basis names')
    for tag,n,m in zip(TYPES,SHAPES[8],COPIES,strict=True):
        tab=doc['basis'][tag]
        need(type(tab) is list and len(tab)==m,'copies')
        for mat in tab:
            need(type(mat) is list and 0<len(mat)<=3003,'width')
            seen=set()
            for col in mat:
                need(type(col) is list and len(col)==2,'column')
                e,values=col
                need(type(e) is list and len(e)==6 and all(type(i) is int and 0<=i<=8 for i in e) and sum(e)<=8,'exponent')
                need(tuple(e) not in seen,'duplicate tensor')
                seen.add(tuple(e))
                need(type(values) is list and 0<len(values)<=32,'width')
                z=-1
                for u in values:
                    need(type(u) is list and len(u)==2 and all(type(b) is int for b in u),'integer pair')
                    i,a=u
                    need(z<i<n and 0<abs(a)<=1<<USHIFT,'basis index')
                    z=i
    for name,(_,n,_) in inventory().items():
        unpack(doc['grams'][name],n)
def stream(doc,keys):
    table=doc['basis']
    yield 'v1 '+str(len(keys))
    for key in keys:
        d=GROUPS[key]
        yield f'4 {2*d} {sum(n>0 for n in SHAPES[d])}'
        for tag,n,m in zip(TYPES,SHAPES[d],COPIES,strict=True):
            if not n:continue
            yield f'{n} {m} 1'
            yield ' '.join(map(str,doc['grams'][f'sos4_{key}_{tag}']))
            for matrix in table[tag]:
                rows=[]
                for e,vals in matrix:
                    if sum(e)>d:continue
                    use=[(i,a) for i,a in vals if i<n]
                    if use:rows.append(' '.join(map(str,[*e,len(use),*itertools.chain.from_iterable(use)])))
                yield str(len(rows))
                yield from rows
def generate(doc,keys):
    start=time.monotonic()
    text='\n'.join(stream(doc,keys))+'\n'
    p=subprocess.run([A/'cheb'],input=text,text=True,capture_output=True)
    need(p.returncode==0 and not p.stderr,'Cheb '+p.stderr)
    rows=iter(p.stdout.splitlines())
    out={}
    for key in keys:
        d=2*GROUPS[key]
        code,n,D,sz=next(rows).split()
        need(code=='POLY' and int(n)==6 and int(D)==d and 0<int(sz)<=3679,'degree')
        vals={}
        for j in range(int(sz)):
            line=next(rows)
            indices=[int(i) for i in line.split()]
            need(len(indices)==8 and min(indices[:6])>=0 and sum(indices[:6])<=d,'orbit row')
            e=tuple(indices[:6]);size,y=indices[-2:]
            orb=orbit(e)
            need(size==len(orb) and 24%size==0 and e not in vals,'inconsistent orbit')
            for h in orb:vals[h]=y*(24//size)
        need(len(vals)==math.comb(d+6,6) and next(rows)=='END_POLY','orbit coverage')
        out[key]=C.from_dict(vals)
    total=sum(sum(n>0 for n in SHAPES[GROUPS[k]]) for k in keys)
    need(next(rows)==f'PASS {len(keys)} {total} 224' and next(rows,None)==None,'Cheb receipt')
    tell('S4',len(keys),'weights',total,'PSD blocks 224 bits, seconds',round(time.monotonic()-start,2))
    return out
def common_den():
    return 24<<(HSHIFT+2*USHIFT+6)
def test():
    t='v1 1 2 4 1 2 1 1 2 1 3 2 0 1 0 1 1 1 1 1'
    # H=[[2,1],[1,3]]. 2*(2+2x+3x^2) = 7 + 4 T1 + 3 T2.
    good='POLY 1 4 5\n0 1 7\n1 1 4\n2 1 3\n3 1 0\n4 1 0\nEND_POLY\nPASS 1 1 224\n'
    for i,s in enumerate([t,t+' 7',t.replace('2 1 3','2 1 -3'),t.replace('2 1 3','2 1 3.25'),t[:-2],t.replace('2 1 3','2 1 0')]):
        p=subprocess.run([A/'cheb'],input=s,text=True,capture_output=True)
        if not i:need(p.returncode==0 and p.stdout==good and not p.stderr,'low-degree sign')
        else:need(p.returncode!=0 and 'FAIL' in p.stderr,'invalid accepted')
    tell('PASS exact product and five input controls')
def build(path,sol):
    import numpy as np
    with np.load(sol,allow_pickle=False) as o:
        pack=packet(dict(o),basis())
    write_pack(path,pack)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path);p.add_argument('sol',type=Path)
    p.add_argument('--group',choices=GROUPS)
    v=p.parse_args()
    test()
    build(v.out/'S4.json.zst',v.sol)
    doc=read_pack(v.out/'S4.json.zst')
    validate(doc)
    values=generate(doc,[v.group] if v.group else list(GROUPS))
    tell('PASS_S4_TERMS',[(k,len(x)) for k,x in values.items()])
