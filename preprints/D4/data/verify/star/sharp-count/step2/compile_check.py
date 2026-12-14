"""Build a fresh 224-bit checker. The output directory must already exist."""
from pathlib import Path
import shlex,subprocess,sys
A=Path(__file__).resolve().parent
W=A.parent
P=W.parent/'marchal-cells/cpp/b24/zonal'
BASE=['/usr/bin/clang++','-std=c++20','-O3','-Wall','-Wextra','-Werror','-Wno-deprecated-literal-operator','-fno-fast-math','-ffp-contract=off']
def build(out,name,files,libs=('flint',)):
    ld=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs',*libs],text=True))
    dst=out/name
    if dst.exists():raise ValueError('require a fresh binary file')
    cmd=BASE+files+ld+['-lgmpxx','-o',dst]
    print('BUILD',shlex.join([str(s) for s in cmd]),flush=True)
    subprocess.run(cmd,check=True)
    return dst
def scalar(out):return build(out,'strict',[A/'proof/strict.cpp'])
def frame(out):return build(out,'ps14',['-Wno-unused-parameter',P/'src/ps.cpp',P/'tools/b24_ps.cpp'])
def cheb(out):return build(out,'cheb',[W/'quartet/cheb.cpp'])
def griddata():
    return 'D4-STRICT-v1 8000000 2560\n'+''.join(f'{j*2000} {(j+1)*2000} 1\n' for j in range(8320,10880))
if __name__=='__main__':
    scalar(Path(sys.argv[1]))
