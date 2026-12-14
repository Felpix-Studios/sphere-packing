"""Input controls, exact endpoint tests and a replay without reading solver candidates."""
from axverify import *
from copy import deepcopy
def neg(action):
    try:action()
    except ValueError:return 1
    raise AssertionError('accepted bad input')
def run(root):
    a=root/'interval.json';m=read(a)
    s=0
    c,b,b1,q=(Q(m[t]) for t in ['c','b','bmin','q'])
    p=read(W/'jobs'/m['lower']/'low.json')
    for name,v in [('F0',-1),('SX',1.5),('U12',True),('A4',0),('eta',-1)]:
        z=deepcopy(p);z['gram'][name][0]=v
        s+=neg(lambda:lo.grams(z))
    z=deepcopy(p);z['gram']['S2_0_1'].pop()
    s+=neg(lambda:lo.grams(z))
    z=deepcopy(p);del z['gram']['SB_s_triv']
    s+=neg(lambda:lo.grams(z))
    s+=neg(lambda:l.rational('2/4'))
    s+=neg(lambda:l.rational(3.0))
    s+=neg(lambda:l.unique([('x',1),('x',1)]))
    s+=neg(lambda:l.sparse([[1,0,0,'1'],[1,0,0,'2']],3,1,True))
    s+=neg(lambda:l.sparse([[.5,0,0,'1']],3,1,True))
    s+=neg(lambda:verify_price(p,c,['-1']*24))
    s+=neg(lambda:envelope(q,c,b,b1-Q(1,100)))
    s+=neg(lambda:envelope(q,c,b-Q(1,100),b1))
    s+=neg(lambda:interval(Q(1,25),Q(1,5),q,c,b,b1,Q(1),Q(0)))
    s+=neg(lambda:interval(Q(1,25),Q(2,25),q,c,b,b1,Q(0),Q(0)))
    s+=neg(lambda:interval(Q(1,25),Q(2,25),q,c,b,b1,Q(1),Q(0),5.5))
    s+=neg(lambda:lo.box_bound(X,c,b,Q(1,2)))
    need(s==19 and radius(1-Q(107,2500))<Q(503,250),'controls')
    need(rlo**2<8<rhi**2 and cbrtlo(Q(1,8))==Q(1,2),'roots')
    tell('controls',s,'rejections and .0428 endpoint PASS')
    lo.r.sos.validate(lo.r.sos.read_pack(W/'jobs'/m['quartet']/f"S4-{m['index']}.json.zst"))
    need(verify(a)==(Q(107,2500),Q(9,100)),'coverage')
if __name__=='__main__':
    ctx.threads=1;ctx.prec=224
    run(W/'jobs/s2axp1')
