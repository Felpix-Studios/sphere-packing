"""Replay small excess certificate after reexport.py. Run from repository root."""
import json,os,sys,subprocess,math,copy
from pathlib import Path
from charge import need,expand,unique,Q,A
from extract import rat
from qbound import halves,bern
W=A.parent;J=W/'jobs'
def run(cmd,word):
    print('RUN',*cmd,flush=True)
    p=subprocess.run(cmd,capture_output=True,text=True)
    print(p.stdout,end='',flush=True);print(p.stderr,file=sys.stderr,end='',flush=True)
    need(p.returncode==0 and not p.stderr and p.stdout.count(word)==1 and p.stdout.endswith('\n'),word)
    return p.stdout
def bad(fun,*args):
    try:fun(*args)
    except (ValueError,TypeError):return
    raise RuntimeError('negative control')
def main():
    source=J/'anti4/proposal6.json'
    o=json.loads(source.read_text(),object_pairs_hook=unique)
    for change in (lambda z:z.update(scale=1.001),lambda z:z.update(cap='1/2'),lambda z:z.update(d=True),
            lambda z:z['fac']['F2'][0].pop(),lambda z:z['fac']['F0'].pop(),lambda z:z['fac'].pop('F2'),
            lambda z:z['fac']['F0'][0].__setitem__(2,0.01),lambda z:z['fac']['F2'][1].__setitem__(0,False),
            lambda z:z['fac']['q'][0].__setitem__(0,0),lambda z:z.update(w='-100')):
        p=copy.deepcopy(o);change(p);bad(expand,p)
    bad(unique,[('x',1),('x',2)]);bad(rat,'3.125')
    for t in ('1 3 1 0.1 1\n','1 3 1 -1/0 1\n','1 3 1 2 1\n','1 3.5 2\n','1 3 1\n','1 3 1 '+'-1 1 '*3+'-1 '*27+'trailing\n'):
        p=subprocess.run([A/'strict'],capture_output=True,input=t,text=True)
        need(p.returncode==1 and 'FAIL' in p.stderr and 'PASS_ARB' not in p.stdout,'strict control')
    need(halves([-5,0,1],[3],0)==([-5,-2,0],[0,1,1]),'upward rounding')
    need(bern({(1,):Q(1)},[2])==[-1,Q(20001,40000)],'coordinate check')
    print('PASS 18 rejection controls, two Bernstein examples')
    u=run([sys.executable,'-I',A/'verify_sos.py',J/'quartet1'],'VERIFIED p4 1/1600 cases 19 excluded 36 leaves 20')
    need('VERIFIED 50 active SOS blocks and 46 nonangular weights' in u and u.count('VERIFIED angular block')==6,'SOS')
    run([sys.executable,A/'proof.py',source,'--threads','3'],'VERIFIED opposite charge at sigma<=1/10000')
    run([sys.executable,A/'independent.py',source],'VERIFIED independent opposite charge 10')
    run([sys.executable,A/'constants.py'],'VERIFIED constants.')
    print('PASS 24-site perturbation, conditional on published identities and written geometry')
if __name__=='__main__':main()
