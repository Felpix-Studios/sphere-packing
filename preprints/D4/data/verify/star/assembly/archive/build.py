"""Compile and rerun one exact verifier on the original textual archive."""
import sys,subprocess,hashlib,shlex
from pathlib import Path
A=Path(__file__).resolve().parent
N=A.parents[1]
M=N/'marchal-cells'
D=M/'cpp/b24'
ARCH=D/'archive_extracted/LasserreSphericalCodes/proofs/4_24'
ENV=N/'sharp-count/step2/proof'
def run(cmd,**kw):
    cmd=list(map(str,cmd))
    print(shlex.join(cmd),flush=True)
    return subprocess.run(cmd,check=True,**kw)
def build(out,mode):
    if mode not in ['census','identities']:raise ValueError('unknown target')
    exe=out/mode
    if exe.exists():raise ValueError('refuse to reuse executable')
    options=subprocess.check_output(['pkg-config','--cflags','--libs','flint','libzstd','yyjson'],text=True)
    c=['/usr/bin/clang++','-O3','-std=c++20','-fno-fast-math','-ffp-contract=off','-Wall','-Wextra','-Werror','-Wno-deprecated-literal-operator','-I'+str(ENV)]
    run(c+[A/(mode+'.cpp'),'-o',exe,*shlex.split(options),'-lgmpxx','-lgmp'])
    print('executable',hashlib.sha256(exe.read_bytes()).hexdigest(),flush=True)
    args=[exe,ARCH]
    if mode=='identities':args.extend([D/'zonal/build/ps14',M/'b24paths/path3a2'])
    run(args)
if __name__=='__main__':
    if len(sys.argv)!=3:raise ValueError('usage: build.py OUT TARGET')
    out=Path(sys.argv[1]).resolve()
    out.mkdir(exist_ok=True)
    build(out,sys.argv[2])
