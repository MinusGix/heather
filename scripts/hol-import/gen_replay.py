"""Emit Heather replay files for hardware observations.

python3 -I gen_replay.py cases.json outdir chunk [kinds [first last]]
python3 -I gen_replay.py cases.json outdir --split

kinds is a comma-separated subset of exec,fp,avx_fp,avx,x87,mmx,x87_slice5
(or all); first and last index into the selected cases. A case observed under
a recorded processor profile (parse_cases.py) is never selected. A file that
already has an output is left as it is.

--split takes every file of several cases whose output holds no result,
removes that output and gives each of its cases a file to itself: the
evaluator's budget is per file, so one case that exhausts it takes the
others in its file down with it.
"""
import json, sys, os, re
doc = json.load(open(sys.argv[1]))
out, split = sys.argv[2], sys.argv[3] == '--split'
chunk = 1 if split else int(sys.argv[3])
kinds = sys.argv[4] if len(sys.argv) > 4 else 'all'
cases = [c for c in doc['cases'] if (kinds == 'all' or c['kind'] in kinds.split(',')) and c.get('cpu') != 'profile']
first = int(sys.argv[5]) if len(sys.argv) > 5 else 0
last = int(sys.argv[6]) if len(sys.argv) > 6 else len(cases)
def lst(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def perm(p): return 'SqPerm(%s, %s, %s)' % tuple('True' if c == 'T' else 'False' for c in p)
def table(t): return '[' + ', '.join('Pair(%d, %d)' % (a, b) for a, b in t) + ']'
# The processor record and stepping each upstream agreement predicate uses (parse_cases.py).
CPU = {'exec': 0, 'avx': 1, 'fp': 2, 'avx_fp': 2, 'x87': 1, 'mmx': 1, 'x87_slice5': 1}
def call(c):
    reached = c['outcome'] == 'reached'
    single = c['kind'] == 'avx_fp'
    stop = c['rip'] if reached else 0
    uflags = c['flags_after'] if reached and not single else 0
    mask = c['mask'] if reached else 0
    # Without x87 state a case starts from `x87_init LN`: no registers, FCW 0x037F, the rest zero.
    return 'observe(3000, %s, %d, rcp, rsqrt, %d, %s, %d, %d, %s, %d, %d, %d, %s, %d, %s, %s, %d, %s, %d, %s, %s, %d, %d, %d, %d, %d)' % (
        'True' if single else 'False', CPU[c['kind']], c.get('mxcsr', 0x1F80), lst(c.get('ymmh', [])), c.get('fs', 0), c.get('gs', 0),
        lst(c.get('st', [])), c.get('fcw', 0x037F), c.get('fsw', 0), c.get('tags', 0),
        lst(c['bytes']), c['entry'], lst(c['regs']), lst(c['xmm']), c['flags'], lst(c['data']), c['ret'],
        perm(c['perms'][:3]), perm(c['perms'][3:]), stop, uflags, mask, len(c['data_after']), len(c['stack_after']))
def emit(part):
    name = 'replay_' + part[0]['id']          # a module name: the file's first case
    with open('%s/%s.hthr' % (out, name), 'w') as f:
        f.write('import logic;\nimport nat;\nimport pair;\nimport list;\nimport x86isa;\nimport replay_harness;\n\n')
        f.write('def rcp: List<Pair<Nat, Nat>> = %s;\ndef rsqrt: List<Pair<Nat, Nat>> = %s;\n' % (table(doc['rcp']), table(doc['rsqrt'])))
        f.write('def out: List<List<Nat>> = [\n    %s\n];\n' % ',\n    '.join(call(c) for c in part))
    json.dump([c['id'] for c in part], open('%s/%s.ids.json' % (out, name), 'w'))
if split:
    by_id, n = {c['id']: c for c in doc['cases']}, 0
    for f in sorted(os.listdir(out)):
        if not f.endswith('.ids.json'): continue
        ids = json.load(open(os.path.join(out, f)))
        res = os.path.join(out, f[:-len('.ids.json')] + '.out')
        if len(ids) < 2 or not os.path.exists(res) or re.search(r'^\[\[.*\]\]$', open(res).read(), re.M): continue
        os.remove(res)
        for cid in ids: emit([by_id[cid]])
        n += len(ids)
    print('%d cases given a file each' % n)
else:
    sel = cases[first:last]
    for k in range(0, len(sel), chunk):
        part = sel[k:k + chunk]
        if not os.path.exists('%s/replay_%s.out' % (out, part[0]['id'])): emit(part)
