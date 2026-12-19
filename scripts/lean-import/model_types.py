#!/usr/bin/env python3
"""The names of the model's types, from the dumps of all its modules.

    model_types.py <json dir> [-o model-types.json]

Heather has one space of names for types and constructors, and a module that
gets one name from two imports passes neither on. So a constructor that would
be spelled as a type of the model is renamed wherever the type is declared, and
`translate.py` reads this table to know which those are. It is made again
whenever the dumps are.
"""
import json
import os
import sys

sys.dont_write_bytecode = True
from translate import OPEN_NAMESPACES, root_len  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def main(argv):
    src = argv[1]
    out = argv[argv.index('-o') + 1] if '-o' in argv else os.path.join(HERE, 'model-types.json')
    table = {}
    paths = set()
    declared = set()
    for name in sorted(os.listdir(src)):
        if not name.endswith('.json'):
            continue
        with open(os.path.join(src, name)) as f:
            d = json.load(f)
        for c in d['consts']:
            if c['mod'] != '':
                continue
            declared.add(c['name'])
            if not (c['kind'] == 'induct' or (c['kind'] == 'defn' and c['retHead'] == '$sort')):
                continue
            paths.add(c['name'])
            parts = c['name'].split('.')
            # `X86.Choice` is `Choice` in Heather, and so is `X86.Insn.Reg` `Reg`; a type under
            # another (`X86.Sem.Env`) is `Sem_Env` or `Sem::Env`, which no constructor is
            # spelled as
            if len(parts) == root_len(parts) + 1:
                table.setdefault(parts[-1], d['module'])
    # a namespace that is not written must hide nothing: `X86.Insn.f` and `X86.f` would be one name
    for ns in OPEN_NAMESPACES:
        outer = ns.rsplit('.', 1)[0]
        both = sorted(n for n in declared if n.startswith(ns + '.') and outer + n[len(ns):] in declared)
        if both:
            sys.exit(f'model_types.py: {ns} cannot be left unwritten; also declared outside it: {both[:8]}')
    with open(out, 'w') as f:
        json.dump(table, f, indent=0, sort_keys=True)
        f.write('\n')
    # every type by its full Lean name, for the path rule: a definition's owner in Heather is the
    # longest prefix of its name that is a type (`translate.heather_path`)
    with open(os.path.join(os.path.dirname(out), 'model-type-paths.json'), 'w') as f:
        json.dump(sorted(paths), f, indent=0)
        f.write('\n')
    print(f'{len(table)} type names, {len(paths)} types', file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv)
