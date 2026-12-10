"""Emit Heather replay files for hardware observations: python3 -I gen_replay.py cases.json outdir chunk [first last]"""
import json, sys
cases = json.load(open(sys.argv[1]))
out, chunk = sys.argv[2], int(sys.argv[3])
first = int(sys.argv[4]) if len(sys.argv) > 4 else 0
last = int(sys.argv[5]) if len(sys.argv) > 5 else len(cases)
def lst(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def perm(p): return 'SqPerm(%s, %s, %s)' % tuple('True' if c == 'T' else 'False' for c in p)
def call(c):
    reached = c['outcome'] == 'reached'
    stop = c['rip'] if reached else 0
    uflags = c['flags_after'] if reached else 0
    mask = c['mask'] if reached else 0
    return 'observe(3000, %s, %d, %s, %s, %d, %s, %d, %s, %s, %d, %d, %d, %d, %d)' % (
        lst(c['bytes']), c['entry'], lst(c['regs']), lst(c['xmm']), c['flags'], lst(c['data']), c['ret'],
        perm(c['perms'][:3]), perm(c['perms'][3:]), stop, uflags, mask, len(c.get('data_after', [])), len(c.get('stack_after', [])))
sel = cases[first:last]
for k in range(0, len(sel), chunk):
    part = sel[k:k + chunk]
    name = 'replay_%05d' % (first + k)
    with open('%s/%s.hthr' % (out, name), 'w') as f:
        f.write('import logic;\nimport nat;\nimport list;\nimport x86isa;\nimport replay_harness;\n\n')
        f.write('def out: List<List<Nat>> = [\n    %s\n];\n' % ',\n    '.join(call(c) for c in part))
    json.dump([c['id'] for c in part], open('%s/%s.ids.json' % (out, name), 'w'))
