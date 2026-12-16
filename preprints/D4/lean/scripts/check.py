#!/usr/bin/env python3
"""Rebuild and audit the kernel proof with the stock Lean executable.

The source inventory and numerical input files are independent of any
compiled local library. Only external libraries may be on LEAN_PATH.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
INDEX = 'scripts/manifest.json'
LEAN = '4.33.1'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
MANIFEST = 'ebbb78cbaa4fe6925aeae34c7490f56508a6762c253d5ef9dfe640cd63554f90'
ENTRY = ('EndStatement', 'PaperStatements', 'SpherePacking')
SUPPLEMENTS = ('README.md', 'docs/INDEX.md', 'docs/PROOF.md', 'docs/VERIFYING.md',
               'scripts/check.sh', 'scripts/check.py', 'scripts/type-audit/cross.py',
               'scripts/type-audit/Inspect.lean', 'scripts/type-audit/Specification.lean',
               'scripts/type-audit/ExternalClosure.lean')
PINS = {
    'lean-toolchain': '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71',
    'lakefile.toml': 'dd94a32d47c2c40581294b519331620448f636cbf47c1ca53e89bba5f45210e3',
    'lake-manifest.json': '751052e1988bb6198d99a74b335b0b3f5146a88856f09a10a525148610610d19',
}
DIAGNOSTICS = {
    'AuditClosure.lean': '9105a5469623976210527f9025f40fb1dee8d04c8b04cfa1e1b5013974315181',
    'ReplayLocal.lean': '0644b0c26e1d7fd70a4cae0bc65e0c51717dae53f5e6a26c8c5fb711f33fb502',
}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
STATEMENTS = {
    'EndStatement': 'ddea1838afd43145e693983a6eff38a966d85ffcea5398a8a1952f2c091b03d2',
    'PaperStatements': '9448fd8d48505a0de4a354fa13cd5798a3b8f6d63962121c17fe39b2a5bd6caf',
    'SpherePacking': 'f3a30471efc0e34add55946c8eec69b64148c324dbae8d3d726a52d9968a5a48',
    'PackingTheorem4': '94b8787493b8d91cf4dd36cf186e22e08c42d00f99f60990896378db37d54543',
    'SpherePacking4': 'c1830482c3f7021be2e61a2bff19d1fe4e70c5a9fb8a29b65ed4c316da6e36c5',
}
REPORTS = {
    'KernelScope': [
        'SpherePacking4.sphere_packing', 'SpherePacking4.upper_bound',
        'SpherePacking4.all_balls', 'SpherePacking4.disjoint_ball_density',
        'SpherePacking4.finite_volume', 'D4.Global.count_checked',
        'D4.Global.pairing_checked', 'D4.Cell.cell_signs',
    ],
    'SpherePacking': ['SpherePacking.' + n for n in (
        'optimal_density', 'optimal_centre_density', 'attainment', 'periodic_uniqueness',
        'theorem_1_1_a', 'theorem_1_1_b', 'theorem_1_1_c', 'theorem_1_1',
        'proposition_2_1', 'one_hole', 'open_balls',
    )],
}
TARGETS = [n for group in REPORTS.values() for n in group]
MOD = r'[A-Za-z][A-Za-z0-9_]*'
IMP = re.compile(r'(?m)^import ([a-zA-Z0-9_.]+)$')
FORBIDDEN = re.compile(
    r'\b(?:native_decide|sorry|sorryAx|implemented_by|ofReduceBool|ofReduceNat|'
    r'skipKernelTC|trustCompiler|axiom|admit|unsafe)\b|\+native\b|'
    r'(?m:^\s*(?:opaque|extern|partial|prelude|public import|private import)\s)')
REPORT = re.compile(r"(?m)^'([^\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$")
READERS = {'CountGramRead', 'CreditMatrixLit', 'SpinLiteral', 'SievePairData'}
# The witness files read by READERS. Row I of the marked quartet count is gone.
WITNESSES = frozenset(
    {'Spin' + t + '.coeff' for t in ('Mass', 'II', 'U', 'Match')} |
    {'data/gram/CreditSet' + str(i) + '.matrix' for i in range(1, 12)} |
    {'data/gram/CountQuartet' + t + k + '.matrix' for t in ('Mass', 'II', 'U')
     for k in ('One', 'Es1', 'Det4', 'Es2', 'Em1')})
RESERVED = {'Init', 'Std', 'Lean', 'Mathlib', 'Report', 'AuditClosure', 'ReplayLocal',
            'Lake', 'Batteries', 'Qq', 'Aesop', 'ProofWidgets', 'ImportGraph',
            'LeanSearchClient', 'Plausible', 'LeanChecker', 'LeanIR', 'Leanc', 'LakeMain'}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    def distinct(pairs):
        d = dict(pairs)
        need(len(d) == len(pairs), 'duplicate JSON key')
        return d
    def invalid_number(text):
        raise ValueError('nonfinite number ' + text)
    return json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=distinct,
                      parse_constant=invalid_number)

def same(first, second):
    # A Boolean or floating point value must never stand in for an exit code.
    def canonical(record):
        return json.dumps(record, sort_keys=True, allow_nan=False)
    return canonical(first) == canonical(second)

def write(path, data):
    tmp = path.with_suffix(path.suffix + '.part')
    tmp.write_text(json.dumps(data, sort_keys=True, indent=1) + '\n', encoding='utf-8')
    tmp.replace(path)

def natural(text):
    need(re.fullmatch('0|[1-9][0-9]*', text), 'invalid count')
    return int(text)

def package_key(entry):
    """Lean may stop at a directory or any path named PACKAGE.olean."""
    name = entry.name.casefold()
    for suffix in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'):
        if name.endswith(suffix):
            return name.removesuffix(suffix)
    return name if entry.is_dir() else None

def check_local_roots(modules, roots, *, auditor=False):
    names = {n.casefold(): n for n in modules}
    reserved = {n.casefold() for n in RESERVED}
    need(len(names) == len(modules) and not reserved.intersection(names), 'local module collision')
    for root in roots:
        for entry in root.iterdir():
            key = package_key(entry)
            if key is None:
                continue
            if auditor and entry.name == 'AuditClosure.olean':
                need(entry.is_file() and not entry.is_symlink(), 'invalid audit object')
                continue
            need(key not in reserved, 'external library or tool in local root ' + str(entry))
            if key in names:
                need(not auditor and entry.name == names[key] + '.olean'
                     and entry.is_file() and not entry.is_symlink(),
                     'ambiguous local module ' + str(entry))

def imports(name, text):
    found = IMP.findall(text)
    need(len(set(found)) == len(found) == len(re.findall(r'(?m)^\s*import\s', text)),
         'ambiguous imports in ' + name)
    if FORBIDDEN.search(text):
        # Two unchanged prose comments use the words "admit" and "axiom".
        # Executable proof dependencies are checked again in Lean itself.
        code = re.sub(r'/-(?s:.*?)-/|--[^\n]*', '', text)
        need(not FORBIDDEN.search(code), 'prohibited proof feature in ' + name)
    need(not re.search(r'(/Users/|d4-private-repo|\.\./|include_str)', text),
         'non-local data reference in ' + name)
    if re.search(r'IO\.FS\.|FilePath|__dir__', text):
        need(name in READERS, 'unexpected file access in ' + name)
    return found

def order_for(manifest):
    rows = manifest['modules']
    libs = set(manifest['external'])
    need(all(re.fullmatch(MOD, name) for name in rows), 'bad local name')
    folded = {name.casefold() for name in rows}
    need(len(folded) == len(rows) and not folded & {n.casefold() for n in RESERVED},
         'ambiguous or reserved local name')
    need(all(type(r['imports']) is list and len(set(r['imports'])) == len(r['imports'])
             for r in rows.values()), 'invalid import list')
    need(libs == ({'Init'} | {dep for r in rows.values() for dep in r['imports'] if dep not in rows}),
         'wrong external dependencies')
    need(sorted(libs) == manifest['external'] and all(
        re.fullmatch(r'(?:Mathlib|Lean|Init|Std)(?:\.[A-Za-z0-9_]+)*', k) for k in libs),
         'unexpected library import')
    graph = {k: [d for d in r['imports'] if d not in libs] for k, r in rows.items()}
    order = list(TopologicalSorter(graph).static_order())
    need(set(order) == set(rows), 'incomplete import graph')
    need(set(ENTRY) <= set(rows) and 'KernelScope' in rows, 'missing public modules')
    need(not graph['EndStatement'] and graph['PaperStatements'] == ['EndStatement']
         and graph['SpherePacking'] == ['PaperStatements', 'KernelScope'],
         'unexpected dependencies of the public statements or proofs')
    missing = ['SpherePacking']
    used = set()
    while missing:
        name = missing.pop()
        if name not in used:
            used.add(name)
            missing.extend(graph[name])
    need(used == set(rows), 'missing or unreachable proof modules')
    # The larger polynomial calculations can occur early in the replay.
    # Check the supplied order against every actual dependency before use.
    if 'order' in manifest:
        order = manifest['order']
        need(type(order) is list and len(order) == len(rows) and set(order) == set(rows),
             'invalid replay coverage')
        seen = set()
        for name in order:
            need(set(graph[name]) <= seen, 'replay order error at ' + name)
            seen.add(name)
    return order

def relative_source(name, entry, base, *, audit=False):
    """The proof, numerical witnesses and audit programs must travel together."""
    need(not Path(name).is_absolute() and '..' not in Path(name).parts, 'nonlocal input')
    loc = entry['path']
    if audit:
        valid = loc == 'scripts/audit/' + name
    elif name in {module + '.lean' for module in ENTRY}:
        valid = loc == name
    else:
        valid = re.fullmatch(r'SpherePacking/[A-Za-z][A-Za-z0-9]*/' + re.escape(name), loc)
    need(valid, 'unexpected source location for ' + name)
    p = base / loc
    need(p.is_file() and not p.is_symlink() and p.resolve() == Path(os.path.abspath(p)),
         'missing file or link ' + loc)
    need(type(entry['bytes']) is int and 0 < entry['bytes'] == p.stat().st_size and
         digest(p) == entry['sha256'], 'input mismatch in ' + loc)
    return p

def toolchain(base):
    root = base
    for name, h in PINS.items():
        p = root / name
        need(p.is_file() and not p.is_symlink() and digest(p) == h, 'changed toolchain input ' + name)
    need((root / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v' + LEAN,
         'toolchain version mismatch')
    packages = read(root / 'lake-manifest.json')['packages']
    need([e['rev'] for e in packages if e['name'] == 'mathlib'] == [MATHLIB],
         'Mathlib revision mismatch')
    return root

def input_inventory(root):
    """Ignore only regular Finder metadata. Never follow links or stage it."""
    need(root.is_dir() and not root.is_symlink(), 'missing or indirect directory ' + str(root))
    actual = set()
    for q in root.rglob('*'):
        need(not q.is_symlink(), 'indirect package member ' + str(q))
        if q.is_dir():
            continue
        need(q.is_file(), 'nonregular package member ' + str(q))
        if q.name != '.DS_Store':
            actual.add(q.relative_to(root).as_posix())
    return actual

def inspector(base=HERE):
    toolchain(base)
    index = base / INDEX
    need(index.is_file() and index.resolve() == index.absolute(), 'missing or indirect proof manifest')
    need(digest(index) == MANIFEST, 'changed proof manifest')
    man = read(index)
    need(man['format'] == 'D4-kernel-2' and man['lean'] == LEAN and man['mathlib'] == MATHLIB,
         'unsupported proof inventory')
    order = order_for(man)
    files = {}
    for n in order:
        r = man['modules'][n]
        p = relative_source(n + '.lean', r, base)
        text = p.read_text(encoding='utf-8')
        need(imports(n, text) == r['imports'] and type(r['serial']) is bool, 'wrong module record ' + n)
        files[n + '.lean'] = p
    for n, h in STATEMENTS.items():
        need(man['modules'][n]['sha256'] == h, 'public theorem or statement changed')
    need(man['modules']['KernelScope']['sha256'] ==
         'a9464259376199d93d80307f862100ec9928e8446d04a299da2e904af28a558d',
         'changed verification targets')
    need(man['targets'] == TARGETS, 'scope')
    need(READERS <= set(man['modules']), 'missing data readers')
    need(set(man['data']) == WITNESSES, 'wrong coefficient inventory')
    for n, entry in man['data'].items():
        files[n] = relative_source(n, entry, base)
    tools = {}
    need(set(man['audit']) == set(DIAGNOSTICS), 'wrong audit files')
    for name, h in DIAGNOSTICS.items():
        rec = man['audit'][name]
        p = relative_source(name, rec, base, audit=True)
        need(rec['sha256'] == h, 'audit mismatch ' + name)
        tools[name] = p
    need({p.name for p in base.glob('*.lean')} == {n + '.lean' for n in ENTRY},
         'unexpected top-level Lean file')
    for folder, entries in [('SpherePacking', files), ('scripts/audit', tools)]:
        root = base / folder
        expected = {p.relative_to(root).as_posix() for p in entries.values() if p.is_relative_to(root)}
        need(input_inventory(root) == expected, 'extra file or missing input under ' + folder)
    for name in SUPPLEMENTS:
        p = base / name
        need(p.is_file() and p.resolve() == p.absolute(), 'missing or indirect file ' + name)
    return man, order, files, tools

def environment(man, root=HERE):
    for name in ('LD_PRELOAD','DYLD_INSERT_LIBRARIES','LEAN_PLUGIN_PATH'):
        need(not os.environ.get(name), 'remove override ' + name)
    cmd = shutil.which('lean')
    need(cmd, 'put Lean on PATH')
    prefix = Path(subprocess.check_output([cmd, '--print-prefix'], cwd=root, text=True).strip())
    lean = prefix / 'bin/lean'
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    need(version.startswith('Lean (version ' + LEAN + ','), 'Lean version mismatch')
    libs = list(dict.fromkeys(Path(p).resolve() for p in os.environ.get('LEAN_PATH', '').split(os.pathsep)
                              if p and Path(p).is_dir()))
    # Lake also puts the package's own build products on LEAN_PATH.
    # A previous local Lake build must never supply part of this proof.
    libs = [p for p in libs if p != (root / '.lake/build/lib/lean').resolve()]
    need(libs, 'set LEAN_PATH to the built external libraries')
    local = set(man['modules']) | {'AuditClosure', 'ReplayLocal', 'Report'}
    roots = list(dict.fromkeys([*libs, (prefix / 'lib/lean').resolve()]))
    local_names = {n.casefold() for n in local}
    for p in roots:
        packages = {package_key(f) for f in p.iterdir()}
        need(not packages & local_names, 'local objects in ' + str(p))
    external = {}
    for name in man['external']:
        suffix = Path(*name.split('.')).with_suffix('.olean')
        package = name.split('.')[0]
        dirs = [p for p in roots if (p / package).is_dir() or (p / (package + '.olean')).exists()]
        need(len(dirs) == 1 and (dirs[0] / suffix).is_file(), 'missing or ambiguous external object ' + name)
        external[name] = digest(dirs[0] / suffix)
    return {'version': version, 'lean': str(lean), 'lean_sha256': digest(lean),
            'libraries': list(map(str, libs)), 'external': external}

def workers():
    value = natural(os.environ.get('D4_THREADS', '1'))
    need(1 <= value <= 6, 'D4_THREADS must be an integer from 1 to 6')
    return value

def lean_env(cfg, local=(), jobs=None):
    env = {k:v for k,v in os.environ.items() if not k.startswith('LEAN_')}
    env['LEAN_PATH'] = os.pathsep.join([*map(str, local), *cfg['libraries']])
    env['LEAN_NUM_THREADS'] = str(workers() if jobs is None else jobs)
    env['LEAN_SYSROOT'] = str(Path(cfg['lean']).parents[1])
    env['PATH'] = str(Path(cfg['lean']).parent) + os.pathsep + env.get('PATH', '')
    return env

def check_report(text, required=()):
    need(not re.search(r'\b(?:sorry|sorryAx|native_decide)\b|: error(?:\(|:)', text), 'bad compiler output')
    reports = {}
    for name, names in REPORT.findall(text):
        axioms = names.split(', ') if names else []
        need(len(axioms) == len(set(axioms)) and set(axioms) <= STANDARD, 'unexpected axiom in ' + name)
        if name in reports:
            need(reports[name] == axioms, 'inconsistent axiom report')
        reports[name] = axioms
    for name in required:
        need(name in reports and set(reports[name]) == STANDARD, 'missing or wrong proof scope ' + name)
    if required:
        need(len(REPORT.findall(text)) == len(required), 'incorrect number of target reports')
        need(text.endswith('\n') and len(text.splitlines()) == len(required) and
             all(REPORT.fullmatch(row) for row in text[:-1].split('\n')),
             'unexpected output in the target axiom report')
    return reports

def report_count(path):
    return len(re.findall(rb'(?m)^#print axioms ', path.read_bytes()))

def check_closure(order, text):
    rows = text.splitlines()
    need(text.endswith('\n') and rows == text[:-1].split('\n'), 'malformed axiom transcript')
    need(len(rows) == len(order) + 1 and rows[-1] == 'END_CLOSURE', 'incomplete axiom audit')
    counts = {}
    for name, row in zip(order, rows[:-1], strict=True):
        f = row.split('\t')
        need(len(f) == 7 and f[:2] == ['MODULE', name] and f[4:] == ['0','0','0'],
             'unexpected postulate, dependency or unsafe declaration in ' + name)
        a, b = map(natural, f[2:4])
        need(b <= a and name not in counts, 'inconsistent census ' + name)
        counts[name] = (a,b)
    need(sum(a for a,_ in counts.values()) == 49290 and
         sum(b for _,b in counts.values()) == 35245, 'wrong declaration totals for this release')
    expected = {'SpherePacking4': (2, 2), 'PackingTheorem4': (14, 5),
                'EndStatement': (17, 5), 'PaperStatements': (17, 7), 'SpherePacking': (13, 11)}
    need(all(counts.get(n) == pair for n, pair in expected.items()),
         'wrong declaration counts for a statement or proof')
    return counts

def check_replay(rows, order, text, census):
    lines = text.splitlines()
    need(text.endswith('\n') and lines == text[:-1].split('\n'), 'malformed replay transcript')
    need(lines and lines[0] == 'CONTROL\tdeclTypeMismatch', 'missing invalid-proof control')
    need(lines[-1] == 'END_REPLAY\t' + str(len(order)), 'incomplete kernel replay')
    i = 0
    repeated = set()
    companions = set()
    repeats_here = companions_here = 0
    for line in lines[1:-1]:
        need(i < len(order), 'extra replay data')
        n = order[i]
        f = line.split('\t')
        need(len(f) >= 2 and f[1] == n, 'replay order mismatch at ' + n)
        if f[0] in ('REPEATED','COMPANION'):
            need(len(f) == 3 and f[2] and f[2].endswith('._unsafe_rec') == (f[0] == 'COMPANION'),
                 'wrong replay tag in ' + n)
            group = companions if f[0] == 'COMPANION' else repeated
            need(line not in group, 'duplicate replay tag in ' + n)
            group.add(line)
            if f[0] == 'COMPANION':
                companions_here += 1
            else:
                repeats_here += 1
            continue
        need(len(f) == 6 and f[0] == 'REPLAY' and f[4] == '0', 'unchecked declaration in ' + n)
        need(tuple(map(natural, f[2:4])) == census[n], 'kernel and census disagree in ' + n)
        declarations, theorems = census[n]
        need(repeats_here <= theorems and companions_here <= declarations - theorems,
             'more tagged declarations than candidates in ' + n)
        repeats_here = companions_here = 0
        need(f[5].split(',') == ['Init','Init', *rows[n]['imports']], 'object imports differ from source in ' + n)
        i += 1
    need(i == len(order), 'unreplayed modules')
    # These counts are for the pinned D4 sources and toolchain only.
    need(len(repeated) == 59 and len(companions) == 127, 'incomplete extra declaration checks')
    return {'modules': len(order), 'declarations': sum(c[0] for c in census.values()),
            'theorems': sum(c[1] for c in census.values()), 'local_axioms': 0,
            'repeated_theorems': len(repeated), 'recursion_companions': len(companions),
            'nonstandard_dependencies': 0, 'unsafe_declarations': 0, 'invalid_proof_rejected': True}

def reject_controls(rows, order, closure, replay, census):
    """Demonstrate that bad receipts cannot yield a successful summary."""
    def rejected(f, *args):
        try:
            f(*args)
        except ValueError:
            return
        raise ValueError('accepted a deliberately corrupted audit')
    for s in [closure[:-1], closure.split('END_CLOSURE')[0],
              closure.replace('MODULE\tSpherePacking4\t2\t2\t','MODULE\tSpherePacking4\t0\t0\t',1),
              closure.replace('\t0\t0\t0\n','\t1\t0\t0\n',1),
              closure.replace('\t0\t0\t0\n','\t0\t1\t0\n',1),
              closure.replace('\t0\t0\t0\n','\t0\t0\t1\n',1),
              closure.replace('\t0\t0\t0\n','\t0.5\t0\t0\n',1)]:
        rejected(check_closure, order, s)
    for s in [replay[:-1], re.sub(r'(?m)^COMPANION\t.*\n', '', replay, count=1),
              re.sub(r'(?m)^REPEATED\t.*\n', '', replay, count=1),
              replay.replace('REPEATED\t','COMPANION\t',1),
              replay.replace('declTypeMismatch','noRejection',1),
              replay.split('END_REPLAY')[0],
              replay.replace('Init,Init','Init,ExtraLibrary',1),
              replay.replace('REPLAY\t','AXIOM\t',1)]:
        rejected(check_replay, rows, order, s, census)
    rejected(check_report, "'test' depends on axioms: [propext, fictitious]\n")
    rejected(check_report, '', TARGETS)
    valid = ''.join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                    for n in TARGETS)
    rejected(check_report, valid + 'unexpected text\n', TARGETS)
    return 18

def copy_checked(p, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists():
        tmp = target.with_suffix(target.suffix + '.part')
        shutil.copyfile(p, tmp)
        tmp.replace(target)
    need(target.is_file() and not target.is_symlink() and digest(p) == digest(target), 'bad copy ' + str(p))

def export(out, files, tools):
    need(not out.exists(), 'select an unused export path')
    out.mkdir(parents=True)
    for p in (*files.values(), *tools.values()):
        copy_checked(p, out / p.relative_to(HERE))
    for n in (INDEX, *PINS, *SUPPLEMENTS):
        copy_checked(HERE / n, out / n)
    (out / 'scripts/check.sh').chmod(0o755)
    inspector(out)
    print('Standalone export verified', out, flush=True)

def compiler(cfg, name, src, target, serial, libs, log, jobs=None):
    jobs = workers() if jobs is None else jobs
    command = [cfg['lean'], f'-j{jobs}', '-s65536']
    if serial:
        command.append('-DElab.async=false')
    command += ['-o', str(target), name + '.lean']
    start = time.monotonic()
    with log.open('wb') as f:
        code = subprocess.call(command, env=lean_env(cfg, libs, jobs), cwd=src, stdout=f, stderr=subprocess.STDOUT)
    if code or not target.is_file():
        print(log.read_text(encoding='utf-8', errors='replace')[-3000:], file=sys.stderr)
        raise ValueError(f'failed compilation of {name}, exit {code}, log {log}')
    return round(time.monotonic() - start, 3)

def record(name, row, target, log, deps):
    need(target.is_file() and target.stat().st_size and not target.is_symlink(), 'missing object ' + name)
    reports = check_report(log.read_text(encoding='utf-8'), REPORTS.get(name, ()))
    return {'module':name, 'source':row['sha256'], 'serial':row['serial'], 'deps':deps,
            'object':digest(target), 'log':digest(log), 'reports':reports, 'exit':0}

def schedule(order, graph, budget, slots, run, accept):
    """Allow independent imports to build together. Only the coordinator releases dependents."""
    need(type(slots) is dict and set(slots) == set(order) and
         all(type(v) is int and 1 <= v <= budget for v in slots.values()),
         'expected one integer worker allocation per local module')
    sorter = TopologicalSorter(graph)
    sorter.prepare()
    rank = {n:i for i,n in enumerate(order)}
    ready, active = set(), {}
    available = budget
    with ThreadPoolExecutor(max_workers=budget) as pool:
        while sorter.is_active():
            ready.update(sorter.get_ready())
            for name in sorted(ready, key=rank.get):
                jobs = budget if len(ready) == 1 and not active else slots[name]
                if jobs > available:
                    continue
                active[pool.submit(run, name, jobs)] = (name, jobs)
                available -= jobs
                ready.remove(name)
                if not available:
                    break
            need(active, 'no runnable module')
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                name, jobs = active.pop(future)
                accept(name, future.result())
                sorter.done(name)
                available += jobs
    need(not ready and not active and available == budget, 'incomplete schedule')

def build_sources(out, cfg, man, order, files, verify_only):
    obj = out / 'obj'
    check_local_roots(order, [obj])
    need(input_inventory(obj) <= {n + '.olean' for n in order}, 'extra build object')
    done = {}
    overall = {}
    graph = {n:[k for k in man['modules'][n]['imports'] if k in man['modules']] for n in order}
    def run(name, jobs):
        r = man['modules'][name]
        deps = {n:done[n] for n in graph[name]}
        target = obj / (name + '.olean')
        receipt = out / 'receipts' / (name + '.json')
        log = out / 'logs' / (name + '.log')
        source = files[name + '.lean']
        if receipt.exists():
            result = record(name,r,target,log,deps)
            need(same(read(receipt), result), 'stale compile record for ' + name)
        else:
            need(not verify_only, 'missing receipt ' + name)
            need(shutil.disk_usage(out).free > 2**31, 'less than 2 GiB of free space')
            need(not (out / 'STOP').exists(), 'stop requested')
            compiler(cfg,name,source.parent,target,r['serial'],[obj],log,jobs)
            need(digest(source) == r['sha256'], 'source changed while compiling ' + name)
            result = record(name,r,target,log,deps)
            write(receipt, result)
        need(len(REPORT.findall(log.read_text(encoding='utf-8'))) == report_count(source),
             'wrong number of axiom reports for ' + name)
        return result['object'], digest(receipt)
    def accept(name, hashes):
        done[name], overall[name] = hashes
        if not verify_only:
            print(f'{len(done)}/{len(order)}', name, flush=True)
    budget = workers()
    allocation = os.environ.get('D4_WORKER_MAP')
    if allocation and not verify_only:
        schedule(order, graph, budget, read(Path(allocation)), run, accept)
    else:
        for name in order:
            accept(name, run(name, budget))
    need(set(done) == set(overall) == set(order), 'incomplete compile records')
    need(input_inventory(obj) == {n + '.olean' for n in order}, 'extra object')
    return overall

def plans(man, order, objects, root='SpherePacking'):
    report = f'import AuditClosure\nimport {root}\nauditAll "' + ' '.join(order) + '"\n'
    replay = ''.join('EXT\t' + n + '\n' for n in man['external'])
    replay += ''.join(f'LOCAL\t{n}\t{objects[n]}\n' for n in order)
    return report, replay

def audit_lean(out, cfg, man, order, tools, objects, libraries, root='SpherePacking'):
    out.mkdir(parents=True, exist_ok=True)
    check_local_roots(order, libraries)
    check_local_roots(order, [out], auditor=True)
    report, replay = plans(man, order, objects, root)
    (out / 'Report.lean').write_text(report,encoding='utf-8')
    (out / 'plan.tsv').write_text(replay,encoding='utf-8')
    compiler(cfg, 'AuditClosure', tools['AuditClosure.lean'].parent,
             out / 'AuditClosure.olean', True, [], out / 'AuditClosure.log')
    with (out / 'closure.tsv').open('wb') as f:
        subprocess.run([cfg['lean'],f'-j{workers()}','-s65536','Report.lean'],cwd=out,check=True,
                       env=lean_env(cfg,[out,*libraries]),stdout=f,stderr=subprocess.STDOUT)
    check_closure(order, (out / 'closure.tsv').read_text(encoding='utf-8'))
    print('All-declaration axiom audit passed. Rechecking proofs in the kernel.',flush=True)
    # No project library on the search path. The driver reads each named object
    # explicitly and sends its declarations back to the stock Lean kernel.
    with (out / 'replay.tsv').open('wb') as f:
        subprocess.run([cfg['lean'],f'-j{workers()}','-s65536','--run',str(tools['ReplayLocal.lean']),str(out / 'plan.tsv')],
                       cwd=out,check=True,env=lean_env(cfg),stdout=f,stderr=subprocess.STDOUT)

def audit_verify(out,man,order,objects,root='SpherePacking'):
    report, plan = plans(man, order, objects, root)
    need((out / 'Report.lean').read_text(encoding='utf-8') == report and
         (out / 'plan.tsv').read_text(encoding='utf-8') == plan, 'wrong audit plan')
    closure = (out / 'closure.tsv').read_bytes().decode('utf-8')
    replay = (out / 'replay.tsv').read_bytes().decode('utf-8')
    counts = check_closure(order,closure)
    result = check_replay(man['modules'],order,replay,counts)
    result['malformed_reports_rejected'] = reject_controls(man['modules'],order,closure,replay,counts)
    result['checks'] = {k:digest(out / k) for k in
        ('AuditClosure.olean','AuditClosure.log','Report.lean','plan.tsv','closure.tsv','replay.tsv')}
    return result

def process(out, mode, man, order, files, tools):
    cfg = environment(man)
    verify = mode == 'verify'
    config = {'compiler':cfg, 'manifest':digest(HERE / INDEX),
              'checker':digest(Path(__file__).resolve()), 'root':str(HERE)}
    if mode == 'build':
        need(not out.exists(), 'use a new output directory or the resume command')
        out.mkdir(parents=True)
        for d in ('src','obj','logs','receipts'):
            (out / d).mkdir()
        write(out / 'config.json',config)
    else:
        need(same(read(out / 'config.json'), config), 'compiler, libraries or input changed')
    need(not (out / 'STOP').exists(), 'stop requested')
    # The library uses bare module names. Stage those names in a single
    # directory. Each reader uses the same relative data path in both layouts.
    selected = {}
    for name,p in files.items():
        q = out / 'src' / name
        if verify:
            need(q.is_file() and not q.is_symlink() and digest(p) == digest(q), 'changed staged file ' + name)
        else:
            copy_checked(p,q)
        selected[name] = q
    need(input_inventory(out / 'src') == set(selected), 'unexpected staged file')
    receipt_hashes = build_sources(out,cfg,man,order,selected,verify)
    objects = {n:out / 'obj' / (n + '.olean') for n in order}
    if not verify:
        need(not (out / 'STOP').exists(), 'stop requested before the kernel audit')
        audit_lean(out / 'audit',cfg,man,order,tools,objects,[out / 'obj'])
    result = audit_verify(out / 'audit',man,order,objects)
    result['compiler'] = cfg['version']
    result['manifest'] = config['manifest']
    result['targets'] = {n: axioms for module in REPORTS
                         for n, axioms in read(out / 'receipts' / (module + '.json'))['reports'].items()}
    need(set(result['targets']) == set(TARGETS), 'incomplete theorem reports')
    result['receipts'] = receipt_hashes
    if verify:
        need(same(read(out / 'verified.json'), result), 'verification receipt mismatch')
    else:
        need(receipt_hashes == build_sources(out,cfg,man,order,selected,True), 'objects changed during audit')
        need(all(digest(selected[n]) == digest(p) for n,p in files.items()), 'staged sources changed')
        need(same(inspector()[0], man) and same(environment(man), cfg), 'configuration changed during build')
        write(out / 'verified.json',result)
    print(json.dumps({k:v for k,v in result.items() if k not in ('receipts','checks')},indent=2))

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest='mode',required=True)
    sub.add_parser('sources', help='validate files, coefficients and reachable module graph')
    for mode, msg in [('export','make a stand-alone source tree'),
                      ('build','compile from an empty directory, audit, and replay in the kernel'),
                      ('resume','validate completed modules and continue a partial build'),
                      ('verify','check existing products, dependencies, compiler logs and audit results')]:
        p = sub.add_parser(mode, help=msg)
        p.add_argument('directory',type=Path)
    a = ap.parse_args()
    man, order, files, tools = inspector()
    print('Verified',len(order),'local sources and',len(man['data']),'data files',flush=True)
    if a.mode == 'sources':
        return
    out = a.directory.resolve()
    need(not out.is_relative_to(HERE), 'choose a directory outside the source package')
    if a.mode == 'export':
        export(out,files,tools)
    else:
        process(out,a.mode,man,order,files,tools)

if __name__ == '__main__':
    main()
