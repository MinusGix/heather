"""What a dumped theory is made of: definitions, datatypes, and the library constants it leans on."""
import sys, collections
sys.path.insert(0, __import__('os').path.dirname(__file__))
from sexp import parse_all, s

def walk(t, consts, stats):
    stack = [t]
    while stack:
        t = stack.pop()
        if not isinstance(t, list): continue
        head = t[0]
        if head == 'c':
            consts[s(t[1])] += 1
        elif head == 'a':
            stack.append(t[1]); stack.append(t[2]); stats['app'] += 1
        elif head == 'l':
            stack.append(t[2]); stats['lam'] += 1
        elif head == 'num':
            stats['num'] += 1

forms = parse_all(open(sys.argv[1]).read())
thy = sys.argv[2]
consts, stats = collections.Counter(), collections.Counter()
kinds = collections.Counter(f[0] for f in forms)
hyps = [(s(f[1]), f[2][1]) for f in forms if f[0] == 'definition' and f[2][1] != '0']
for f in forms:
    if f[0] == 'definition':
        walk(f[3], consts, stats)
print('forms', dict(kinds)); print('term nodes', dict(stats))
print('definitions with hypotheses', hyps)
own = {k: v for k, v in consts.items() if k.startswith(thy + '$')}
lib = {k: v for k, v in consts.items() if not k.startswith(thy + '$')}
print(len(own), 'own constants used;', len(lib), 'library constants used')
by_thy = collections.defaultdict(list)
for k, v in sorted(lib.items(), key=lambda kv: -kv[1]):
    by_thy[k.split('$')[0]].append('%s:%d' % (k.split('$', 1)[1], v))
for t, ks in sorted(by_thy.items(), key=lambda kv: -len(kv[1])):
    print(' ', t, len(ks), ' '.join(ks))
