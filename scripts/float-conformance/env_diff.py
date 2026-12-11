"""Compare two outputs of env_vectors: `env_diff.py a.tsv b.tsv [name-a name-b]`.

Reports, per operation and format, how many rows differ in the result and how
many only in the status flags (and in which flags), with one example of each.
"""
import collections
import sys

FLAGS = ['invalid', 'denormal', 'zero-divide', 'overflow', 'underflow', 'inexact']


def load(path):
    rows = {}
    for line in open(path):
        op, fmt, mode, a, b, c, result, flags = line.rstrip('\n').split('\t')
        rows[(op, fmt, mode, a, b, c)] = (result, int(flags, 16))
    return rows


def main(argv):
    left, right = load(argv[1]), load(argv[2])
    names = argv[3:5] if len(argv) >= 5 else ['first', 'second']
    shared = [k for k in left if k in right]
    total, result, flags, example = collections.Counter(), collections.Counter(), collections.Counter(), {}
    for key in shared:
        kind = key[:2]
        total[kind] += 1
        (lr, lf), (rr, rf) = left[key], right[key]
        if lr != rr:
            result[kind] += 1
            example.setdefault(('result',) + kind, (key, left[key], right[key]))
        elif lf != rf:
            which = ' '.join(n for i, n in enumerate(FLAGS) if (lf ^ rf) >> i & 1)
            flags[kind + (which,)] += 1
            example.setdefault(kind + (which,), (key, left[key], right[key]))
    only = (len(left) - len(shared), len(right) - len(shared))
    print(f'{len(shared)} rows in both ({only[0]} only in {names[0]}, {only[1]} only in {names[1]}): '
          f'{sum(result.values())} differ in the result, {sum(flags.values())} only in the flags')

    def show(key, entry):
        (op, fmt, mode, a, b, c), (lr, lf), (rr, rf) = entry
        operands = ' '.join(x for x in (a, b, c) if x != '-')
        return f'{mode} {operands}: {names[0]} {lr} flags {lf:02x}, {names[1]} {rr} flags {rf:02x}'

    for kind, n in sorted(result.items()):
        print(f'  result  {kind[0]} {kind[1]}: {n} of {total[kind]}, e.g. {show(kind, example[("result",) + kind])}')
    for key, n in sorted(flags.items()):
        print(f'  flags   {key[0]} {key[1]} ({key[2]}): {n} of {total[key[:2]]}, e.g. {show(key, example[key])}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
