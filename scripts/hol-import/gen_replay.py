"""Emit Heather replay files for hardware observations.

python3 -I gen_replay.py cases.json outdir chunk [kinds [first last]]

kinds is a comma-separated subset of exec,fp,avx_fp,avx (or all); first and
last index into the selected cases.
"""
import json, sys
doc = json.load(open(sys.argv[1]))
out, chunk = sys.argv[2], int(sys.argv[3])
kinds = sys.argv[4] if len(sys.argv) > 4 else 'all'
cases = [c for c in doc['cases'] if kinds == 'all' or c['kind'] in kinds.split(',')]
first = int(sys.argv[5]) if len(sys.argv) > 5 else 0
last = int(sys.argv[6]) if len(sys.argv) > 6 else len(cases)
def lst(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def perm(p): return 'SqPerm(%s, %s, %s)' % tuple('True' if c == 'T' else 'False' for c in p)
def table(t): return '[' + ', '.join('Pair(%d, %d)' % (a, b) for a, b in t) + ']'
# The processor record and stepping each upstream agreement predicate uses (parse_cases.py).
CPU = {'exec': 0, 'avx': 1, 'fp': 2, 'avx_fp': 2}
def call(c):
    reached = c['outcome'] == 'reached'
    single = c['kind'] == 'avx_fp'
    stop = c['rip'] if reached else 0
    uflags = c['flags_after'] if reached and not single else 0
    mask = c['mask'] if reached else 0
    return 'observe(3000, %s, %d, rcp, rsqrt, %d, %s, %d, %d, %s, %d, %s, %s, %d, %s, %d, %s, %s, %d, %d, %d, %d, %d)' % (
        'True' if single else 'False', CPU[c['kind']], c.get('mxcsr', 0x1F80), lst(c.get('ymmh', [])), c.get('fs', 0), c.get('gs', 0),
        lst(c['bytes']), c['entry'], lst(c['regs']), lst(c['xmm']), c['flags'], lst(c['data']), c['ret'],
        perm(c['perms'][:3]), perm(c['perms'][3:]), stop, uflags, mask, len(c['data_after']), len(c['stack_after']))
sel = cases[first:last]
for k in range(0, len(sel), chunk):
    part = sel[k:k + chunk]
    name = 'replay_' + part[0]['id']          # a module name: the file's first case
    with open('%s/%s.hthr' % (out, name), 'w') as f:
        f.write('import logic;\nimport nat;\nimport pair;\nimport list;\nimport x86isa;\nimport replay_harness;\n\n')
        f.write('def rcp: List<Pair<Nat, Nat>> = %s;\ndef rsqrt: List<Pair<Nat, Nat>> = %s;\n' % (table(doc['rcp']), table(doc['rsqrt'])))
        f.write('def out: List<List<Nat>> = [\n    %s\n];\n' % ',\n    '.join(call(c) for c in part))
    json.dump([c['id'] for c in part], open('%s/%s.ids.json' % (out, name), 'w'))
