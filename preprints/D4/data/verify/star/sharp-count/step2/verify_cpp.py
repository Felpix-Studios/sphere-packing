"""Compile a fresh standalone C++ verifier and require the full Half B result."""
from compile_check import build,W,A,Path
import sys, subprocess

EXPECTED='PASS_HALF_B_CPP dimension=4 covers=local precision=224 grams=1013 coefficients=223839 cells=5120000 strict=23999999/1000000'
def verify(out,reference=None):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True)
    prog=build(out,'audit',[A/'proof/audit.cpp'],('flint','libzstd','yyjson'))
    cmd=[prog,W/'jobs']
    if reference is not None:cmd.append(Path(reference).resolve())
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True) as proc:
        lines=[]
        for line in proc.stdout:
            print(line,end='',flush=True)
            lines.append(line.rstrip())
        code=proc.wait()
    if code!=0:raise SystemExit(code)
    counts={'PASS_PAYLOAD':3,'IDENTITY':3,'POSITIVE':3,'KERNEL':3,'INCIDENCE':3,'PASS_STRICT_CELLS':1,
            'PASS_EXACT_MASS':1,'PASS_EXACT_MARK':2,'RADIAL_PAIR':2,'PASS_QUARTIC_COMPARISON':3 if reference else 0,
            'PASS_FRAME_COMPARISON':int(reference is not None),'PASS_COMPARISON':int(reference is not None)}
    for name,num in counts.items():
        if sum(name in v.split() for v in lines)!=num:raise ValueError('missing or duplicated status '+name)
    if lines[-1]!=EXPECTED:raise ValueError('no final proof receipt')
if __name__=='__main__':
    if len(sys.argv) not in (2,3):raise SystemExit('verify_cpp.py NEW_DIR [PREVIOUS_REPLAY]')
    verify(*sys.argv[1:])
