"""Compile and run the actual-star domain controls on the reviewed exports."""
from pathlib import Path
import subprocess,shlex,sys
G=Path(__file__).resolve().parent
W=G.parent/'sharp-count'
def verify(out):
    out.mkdir(exist_ok=True)
    exe=out/'physical'
    if exe.exists():raise ValueError('occupied')
    options=subprocess.check_output(['pkg-config','--cflags','--libs','flint','libzstd','yyjson'],text=True)
    cmd=['/usr/bin/clang++','-std=c++20','-O3','-fno-fast-math','-ffp-contract=off','-Wall','-Wextra','-Werror','-Wno-deprecated-literal-operator',
         '-I'+str(W/'step2/proof'),str(G/'physical.cpp'),'-o',str(exe),*shlex.split(options),'-lgmpxx']
    print(shlex.join(cmd),flush=True)
    subprocess.run(cmd,check=True)
    subprocess.run([exe,W/'jobs'],check=True)
if __name__=='__main__':
    if len(sys.argv)!=2:raise ValueError('usage: physical.py OUT')
    verify(Path(sys.argv[1]).resolve())
