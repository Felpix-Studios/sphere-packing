"""Small reproducible controls. Run from the project root with the project interpreter."""
from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BENCH = HERE.parents[1] / 'data/five/controls'

def check(condition, text):
    if not condition:
        raise RuntimeError(text)


def tiny_gram_bounds():
    """Recompute the tiny regular box using vertex Gram instead of Cayley-Menger."""
    # 1024 times each squared edge is 4097+t_i with |t_i|<=1.
    gram = [[None]*4 for _ in range(4)]
    e = 4
    for i in range(4):
        gram[i][i] = {():8194, (i,):2}
        for j in range(i+1, 4):
            gram[i][j] = gram[j][i] = {():4097, (i,):1, (j,):1, (e,):-1}
            e += 1
    det = Counter()
    for p in permutations(range(4)):
        sign = (-1)**sum(p[j] > p[i] for i in range(4) for j in range(i))
        product = {():sign}
        for i in range(4):
            result = Counter()
            for a, x in product.items():
                for b, y in gram[i][p[i]].items():
                    result[tuple(sorted(a+b))] += x*y
            product = result
        det.update(product)
    lo = hi = det.pop(())
    for powers, coeff in det.items():
        if any(m % 2 for m in Counter(powers).values()):
            lo -= abs(coeff)
            hi += abs(coeff)
        else:
            lo += min(0, coeff)
            hi += max(0, coeff)
    return lo, hi


def dyadic(q, ulps=0):
    """Canonical hex for q * 2^-44, optionally shifted by one binary64 step."""
    exponent = q.bit_length()-1
    tail = (q << (52-exponent)) + ulps - 2**52
    check(0 < tail < 2**52, 'unexpected dyadic binade')
    return '0x1.'+f'{tail:013x}'.rstrip('0')+f'p{exponent-44:+d}'


def verify_inputs():
    records = json.loads((BENCH/'inputs.json').read_text())
    paths = set()
    for item in records:
        path = BENCH/item['path']
        data = path.read_bytes()
        check(path not in paths and len(data)==item['size'] and
              sha256(data).hexdigest()==item['sha256'], f'input mismatch {path}')
        paths.add(path)
    check(len(paths)==24, 'input manifest')
    return paths


def run(decoder, candidate, work):
    pins = verify_inputs()
    counts = Counter()

    def attempt(name, tasks, records, failure=None, existing=False):
        inp = work/'task.txt'
        rec = work/'records.txt'
        out = work/name
        inp.write_text(tasks)
        rec.write_text(records)
        if existing:
            out.write_bytes(b'keep')
        process = subprocess.run(['nice','-n','10',decoder,inp,rec,out],
                                 capture_output=True, text=True, timeout=10)
        if failure:
            check(process.returncode==1 and 'DECODE FAILED:' in process.stderr and
                  failure in process.stderr and not process.stdout, (name,process))
            check(out.read_bytes()==b'keep' if existing else not out.exists(),name)
            counts['rejected'] += 1
            print('REJECT', name, process.stderr.strip())
            return None
        lines = records.splitlines()
        expected = Counter(row.split()[2] for row in lines)
        check(process.returncode==0 and not process.stderr and process.stdout.startswith(
              f'DECODE PASSED tasks {len(tasks.splitlines())} records {len(lines)} '), (name,process))
        summary = process.stdout.split()
        totals = dict(zip(summary[2::2],map(int,summary[3::2])))
        check(all(totals[tag] == expected[tag] for tag in '012456XSP'), (name,totals))
        result = out.read_bytes()
        check(result.endswith(b'\n') and len(result.splitlines())==len(lines),name)
        counts['accepted'] += 1
        print('ACCEPT',name,process.stdout.strip())
        return result

    # Tiny guarded candidate walk. Both S and P, plus 0,1,2,6 and
    # implicit nodes. Reverse the record order and interleave task indices.
    names = ['t03','t32','t09']
    tasks, rows = [], []
    for name in names+['t06','t16','t31','t10','t08','t02','t12','t01','t11']:
        t, r = BENCH/name/'task.txt', BENCH/name/'records.txt'
        check(t in pins and r in pins, 'unpinned benchmark')
        if name in names:
            rows.extend(str(len(tasks))+line[1:] for line in r.read_text().splitlines(True))
            tasks.append(t.read_text())
        else:
            attempt(name,t.read_text(),r.read_text())
    combined = attempt('merged',''.join(tasks),''.join(reversed(rows)))
    env = dict(os.environ, XCOVER_DUMP=str(work/'worker'))
    worker = subprocess.run([candidate,'check',work/'task.txt',work,'1'],
                            capture_output=True, text=True, env=env, timeout=15,check=True)
    check(f'CHECK PASSED tasks {len(tasks)}:' in worker.stdout and 'failed 0 ' in worker.stdout, worker)
    check((work/'worker').read_bytes()==combined, 'walk byte mismatch')
    print('WORKER MATCH tasks',len(tasks),'records',len(rows),'dump bytes',len(combined))

    base = '4 '*10
    root = base+'-\n'
    fine = base+'0'*90+'\n'
    value = '0 - 2\n'
    gram = '0 - 6\n'
    sym = '0 - 0\n'
    split = '0 - X 6\n0 0 2\n0 1 4\n'
    tiny = '0 - P 0 1 1 1 0x1p-100 0x1p+20\n'
    lo, hi = tiny_gram_bounds()
    print('REGULAR GRAM exact Q bounds',lo,hi)
    endpoint = lambda a,b: f'0 - P 0 1 1 1 {a} {b}\n'
    attempt('exact_both',fine,endpoint(dyadic(lo),dyadic(hi)))
    attempt('low_ulp',fine,endpoint(dyadic(lo,1),dyadic(hi)), 'P not covered')
    attempt('high_ulp',fine,endpoint(dyadic(lo),dyadic(hi,-1)), 'P not covered')

    # A fresh positive slab must be closed at both ends. Check open holes
    # and the unbounded final complement by their output spelling.
    touch = '0 - P 0 1 2 3 0x1p-100 0x1.4p+6 0x1.4p+6 0x1p+20\n'
    closed = attempt('touch',fine,touch)
    check(closed.endswith(b' rest 2 0 0x0p+0 0x1p-100 1 1 0x1p+20 inf 0\n'),'touch complement')
    attempt('ulp_hole',fine,touch.replace('0x1.4p+6 0x1p+20','0x1.4000000000001p+6 0x1p+20'),
            'P not covered')
    attempt('unpaid',fine,touch.replace(' 2 3 ',' 2 1 '),'P not covered')
    check(attempt('overlap',fine,touch.replace('0x1.4p+6 0x1p+20','0x1.3p+6 0x1p+20'))==closed,
          'overlap merge')
    holes = '0 - P 0 1 4 11 0x1p+5 0x1p+9 0x1p-2 0x1p-1 0x1p-1 0x1p+5 0x1p+10 0x1p+11\n'
    h = attempt('holes',fine,holes)
    check(h.endswith(b' rest 4 0 0x0p+0 0x1p-2 1 1 0x1p-1 0x1p+5 1 1 0x1p+9 0x1p+10 1 1 0x1p+11 inf 0\n'),
          'complement order')
    fork = base+'0'*89+'\n'
    parent = '0 - S 0 9 1 1 1 0x1p-100 0x1p+20\n'
    leaves = '0 1 P 0 0\n0 0 P 0 0\n'
    attempt('inherit',fork,parent+leaves)
    attempt('sibling',fork,'0 0 P 0 1 1 1 0x1p-100 0x1p+20\n0 1 P 0 0\n','P not covered')
    attempt('derivative',root,tiny,'derivative sign')
    attempt('singular','5 '*10+'-\n',gram)
    attempt('strict_sym','4 6 '+'4 '*8+'-\n',sym)
    for label, v in [('sorted',[4]*7+[4,6,4]), ('sum',[7,4,4,4,6,6,6,4,4,4])]:
        attempt(label,' '.join(map(str,v))+' -\n',sym)
    attempt('sym_tie','4 5 '+'4 '*8+'-\n',sym,'symmetry')
    attempt('legal_gram',root,gram,'legal lower')
    attempt('legal_out',root,'0 - 1\n','legal lower')
    many = ''.join(base+format(i,'04b')+'\n' for i in range(12))
    reverse = ''.join(f'{i} - 5\n' for i in reversed(range(12)))
    order = attempt('numeric_task_order',many,reverse)
    check([int(row.split()[0]) for row in order.splitlines()]==list(range(12)),'numerical order')
    x = attempt('axis',root,split)
    vals = list(map(int,x.splitlines()[1].split()[3:]))
    check(vals[12:14]==[4194304,4718592] and vals[:2]==[4194304,5242880],'explicit axis')
    for name, t, r, message in [
        ('grid',fine,split,'binary path'), ('repeat_axis',base+'0'*90+'\n',value+'0 0 2\n','binary path'),
        ('deep_axis',base+'0'*89+'\n',split,'1/512 grid'),
        ('no_record',root,'','nonempty'), ('orphan',root,value+'0 0 2\n','below a leaf'),
        ('duplicate',root,value+value,'duplicate record'), ('missing',root,'0 1 2\n','uncovered'),
        ('split_leaf',root,'0 - X 1\n','without children'), ('duplicate_task',root+root,value,'duplicate'),
        ('nested_task',root+fine,value,'nested'), ('no_task','',value,'nonempty'),
        ('missing_task',base+'0\n'+base+'1\n',value,'empty branch'),
        ('bad_task',root,'1 - 2\n','integer'), ('task_eof',root[:-1],value,'newline'),
        ('bad_root','8 '+root[2:],value,'integer'), ('bad_prefix',base+'02\n',value,'binary'),
        ('fraction_task','4.5 '+root[2:],value,'integer'), ('tail_task',root[:-1]+' tag\n',value,'extra field'),
        ('overdepth',base+'0'*91+'\n',value,'binary'), ('space',root,'0  - 2\n','field'),
        ('plus',root,'+0 - 2\n','integer'), ('leading_zero',root,'00 - 2\n','integer'),
        ('fraction',root,'0.5 - 2\n','integer'), ('no_eol',root,value[:-1],'count'),
        ('truncated',root,'0 0 2\n0 1 2','newline'), ('trailing',root,value[:-1]+' 1\n','extra'),
        ('unused',root,'0 - 3\n','kind'), ('unknown',root,'0 - R\n','kind'),
        ('bad_axis',root,split.replace('X 6','X 10'),'integer'),
        ('bad_j',fine,'0 - P 10 0\n','integer'), ('empty_S',fork,'0 - S 0 9 0\n'+leaves,'requires calls'),
        ('large_n',fine,'0 - P 0 65\n','integer'), ('bad_n',fine,'0 - P 0 1 5 1\n','integer'),
        ('bad_mask',fine,'0 - P 0 1 4 16\n','integer'), ('zero_mask',fine,'0 - P 0 1 4 0\n','mask'),
        ('eof_call',fine,'0 - P 0 1 1 1\n','field'),
        ('empty_range',fine,endpoint('0x1p-1','0x1p-1'),'unordered'),
        ('too_small',fine,endpoint('0x1p-101','0x1p+20'),'integer'),
        ('too_large',fine,endpoint('0x1p-1','0x1.0000000000001p+20'),'outside'),
        ('signed_zero',fine,endpoint('0x1p-0','0x1p+20'),'negative zero'),
        ('zero',fine,endpoint('0x0p+0','0x1p+20'),'mantissa'),
        ('nonfinite',fine,endpoint('nan','0x1p+20'),'mantissa'),
        ('trailing_zero',fine,endpoint('0x1.10p-2','0x1p+20'),'fraction'),
        ('too_precise',fine,endpoint('0x1.00000000000001p-2','0x1p+20'),'fraction'),
        ('upper_hex',fine,endpoint('0x1.Ap-2','0x1p+20'),'hex digit'),
        ('negative',fine,endpoint('-0x1p-1','0x1p+20'),'mantissa'),
        ('malformed_unmarked',fine,holes.replace('0x1p-1 0x1p+5','nan 0x1p+5'),'mantissa')
    ]:
        attempt(name,t,r,message)
    attempt('existing',root,value,'new file',existing=True)
    check(not list(work.glob('*.tmp.*')),'leftover partial dump')
    print('CONTROLS PASSED',dict(counts))


if __name__ == '__main__':
    args = argparse.ArgumentParser()
    args.add_argument('decoder',type=Path)
    args.add_argument('checker',type=Path)
    opts = args.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        run(opts.decoder.resolve(),opts.checker.resolve(),Path(folder))
