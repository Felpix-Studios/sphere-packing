#!/usr/bin/env python3
"""Compare the public statements and traverse raw external dependencies.

Run from the source package root, after its ordinary build and verify.
This optional check supplies no declarations to the proof.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
MAIN = '81d80b55eeadc1ca6cca391b86c768f53c343c80da220ab258571ee6793cba5f'
TOOLS = {
    'ExternalClosure.lean': '10f9e0b813a21542351893da24e926be508780ae119b7709fb2dbf133df2f1a5',
    'Inspect.lean': 'a75ea00a008e4d38128d8f504134ef1814424d4b480d96ec09fa5738291609b9',
    'Specification.lean': 'fbf85bb58aeb2723053efa9dc8fc023ef3e8d2c1ec4eb6819959133774509c69',
}
# Inspect.lean reads these objects in this order after the reference.
NAMES = ['PackingTheorem4', 'SpherePacking4', 'EndStatement', 'PaperStatements']
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
BAD = 'Lean.ofReduceBool'
TYPES = ('TYPES\tSpherePacking4.sphere_packing\tSpherePacking4.upper_bound\t2\t5\n'
         'PAPER\tPaperStatements.cubicCount\tPaperStatements.Theorem_1_1_a\t'
         'PaperStatements.OneHole\tPaperStatements.OpenBalls\t4\t4\n')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(p):
    require(p.is_file() and p.resolve() == p, 'missing or indirect file ' + str(p))
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def load_checker(root):
    main = root / 'scripts/check.py'
    require(digest(main) == MAIN, 'unexpected main checker')
    for name, pin in TOOLS.items():
        require(digest(HERE / name) == pin, 'changed ' + name)
    spec = importlib.util.spec_from_file_location('d4_check', main)
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    require(api.HERE == root and api.STANDARD == set(AXIOMS), 'incompatible checker')
    return api


def parse(api, counts, trace, comparison):
    require(comparison == TYPES, 'wrong theorem comparison')
    lines = trace.splitlines()
    require(trace.endswith('\n') and lines == trace[:-1].split('\n'), 'truncated or malformed traversal')
    require(len(lines) == len(counts) + 5 and lines[0] == 'REJECTED\t' + BAD,
            'missing test for native evaluation or incomplete trace')
    for (n, (d, t)), line in zip(counts.items(), lines[1:len(counts)+1], strict=True):
        require(line == f'LOCAL\t{n}\t{d}\t{t}', 'declaration count mismatch in ' + n)
    require(sorted(lines[-4:-1]) == ['ASSUMPTION\t' + k for k in AXIOMS], 'wrong assumptions')
    end = lines[-1].split('\t')
    require(len(end) == 8 and end[0] == 'END', 'missing totals')
    keys = 'modules declarations distinct local_edges roots external external_edges'.split()
    s = dict(zip(keys, (api.natural(k) for k in end[1:]), strict=True))
    require(s['modules'] == len(counts) and s['declarations'] == sum(k for k, _ in counts.values()),
            'wrong totals')
    # Each module rejects duplicate names. Each edge source contributes a
    # set of distinct names. Each external vertex outside the root set has
    # an incoming edge. Local names can themselves also be external roots.
    n, d, r, e = (s[k] for k in ('distinct', 'declarations', 'roots', 'external'))
    a, b = s['local_edges'], s['external_edges']
    # The raw traversal counts distinct local names directly. A repeated
    # theorem in the main replay can also coincide with an external name.
    require(0 < max(pair[0] for pair in counts.values()) <= n <= d and n == 49231 and
            0 < r <= e and len(AXIOMS) <= e and 0 < a <= d * (n + r) and
            r <= a + n and e - r <= b <= e * e and b > 0, 'invalid dependency counts')
    return s


def controls(api, counts, trace, comparison):
    lines = trace.splitlines(keepends=True)
    wrong_count = lines[-1].split('\t')
    wrong_count[3] = str(api.natural(wrong_count[3]) - 1)
    damaged = [
        ([trace[:-1]], comparison), ([trace[:-2]], comparison),
        ([trace.replace('\n', '\u2028', 1)], comparison),
        (lines[1:], comparison), (lines[:-1], comparison),
        (lines[:1]+lines[2:], comparison), (lines[:1]+[lines[2]]+lines[2:], comparison),
        (lines[:-2]+['ASSUMPTION\t'+BAD+'\n',lines[-1]], comparison),
        (lines[:-2]+[lines[-3],lines[-1]], comparison),
        (lines[:-1]+[lines[-1].rstrip() + '.5\n'], comparison),
        (lines[:-1]+[lines[-1].replace('END\t','END\t0\t',1)], comparison),
        (lines[:-1]+['\t'.join(wrong_count)], comparison),
        (lines, comparison.replace('upper_bound', 'wrong_bound')),
        (lines, comparison.replace('\t2\t5','\t1\t5')),
        (lines, comparison.replace('\t2\t5','\t2\t4')),
        (lines, comparison + comparison),
        (lines, comparison.split('\n')[0] + '\n'),
        (lines, comparison.replace('\t4\t4', '\t4\t3')),
        (lines, comparison.replace('PaperStatements.OneHole', 'PaperStatements.Other')),
    ]
    for rows, text in damaged:
        try:
            parse(api, counts, ''.join(rows), text)
        except ValueError:
            continue
        raise ValueError('accepted a damaged cross-check')
    return len(damaged)


def examine(api, out, counts):
    parts = ['Specification.olean', 'reference.log', 'compare.log', 'trace.tsv']
    pins = {k: digest(out / k) for k in parts}
    require((out / parts[0]).stat().st_size > 0 and not (out / parts[1]).read_bytes(),
            'missing reference or unexpected compiler output')
    comparison = (out / parts[2]).read_bytes().decode('utf-8')
    trace = (out / parts[3]).read_bytes().decode('utf-8')
    stats = parse(api, counts, trace, comparison)
    negatives = controls(api, counts, trace, comparison)
    return dict(comparisons=6, negative_type_tests=9, external_negative_test=BAD,
                assumptions=AXIOMS, traversal=stats, damaged_reports_rejected=negatives, files=pins)


def proof(api, build):
    man, order, files, tools = api.inspector()
    api.process(build, 'verify', man, order, files, tools)
    cfg = api.environment(man)
    require(api.same(cfg, api.read(build / 'config.json')['compiler']), 'library change')
    report = api.read(build / 'verified.json')
    require(set(report['targets']) == set(api.TARGETS) and
            all(sorted(v) == AXIOMS for v in report['targets'].values()), 'unexpected targets')
    require(api.same(report['repeated_theorems'], 59) and
            api.same(report['recursion_companions'], 127), 'unexpected duplicate or companion count')
    require(order[-1] == 'SpherePacking' and all(k in order for k in NAMES), 'missing theorem')
    closure = (build / 'audit/closure.tsv').read_bytes().decode('utf-8')
    counts = api.check_closure(order, closure)
    record = dict(checker=MAIN, tools=TOOLS, cross=digest(HERE / 'cross.py'),
                  verification=digest(build / 'verified.json'), configuration=digest(build / 'config.json'),
                  plan=digest(build / 'audit/plan.tsv'))
    return record, cfg, counts


def run(api, out, build, cfg):
    ref = out / 'Specification.olean'
    api.compiler(cfg, 'Specification', HERE, ref, True, [], out / 'reference.log')
    args = [('Inspect.lean', [ref, *[build / 'obj' / (k+'.olean') for k in NAMES]], 'compare.log'),
            ('ExternalClosure.lean', [build / 'audit/plan.tsv', BAD], 'trace.tsv')]
    for program, inputs, name in args:
        with (out / name).open('xb') as f:
            subprocess.run([cfg['lean'], f'-j{api.workers()}', '-s65536', '--run', str(HERE/program), *map(str,inputs)],
                           cwd=out, env=api.lean_env(cfg), stdout=f, stderr=subprocess.STDOUT, check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=['run','verify'])
    p.add_argument('build', type=Path)
    p.add_argument('out', type=Path, help='Use a new directory for run')
    a = p.parse_args()
    root = HERE.parents[1]
    build, out = a.build.resolve(), a.out.resolve()
    require(out != build and not out.is_relative_to(root) and
            not out.is_relative_to(build), 'choose a separate diagnostic directory')
    api = load_checker(root)
    meta, cfg, counts = proof(api, build)
    if a.action == 'run':
        out.mkdir()
        run(api, out, build, cfg)
        require(api.same(meta, proof(api, build)[0]), 'proof changed during check')
    result = dict(inputs=meta, **examine(api, out, counts))
    path = out / 'cross.json'
    if a.action == 'run':
        api.write(path, result)
    require(api.same(result, api.read(path)), 'wrong saved diagnostic result')
    print(json.dumps({k:v for k,v in result.items() if k not in ('inputs','files')},indent=2))


if __name__ == '__main__':
    main()
