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

HERE = os.path.dirname(os.path.abspath(__file__))


def main(argv):
    src = argv[1]
    out = argv[argv.index('-o') + 1] if '-o' in argv else os.path.join(HERE, 'model-types.json')
    table = {}
    for name in sorted(os.listdir(src)):
        if not name.endswith('.json'):
            continue
        with open(os.path.join(src, name)) as f:
            d = json.load(f)
        for c in d['consts']:
            if c['mod'] != '':
                continue
            if not (c['kind'] == 'induct' or (c['kind'] == 'defn' and c['retHead'] == '$sort')):
                continue
            parts = c['name'].split('.')
            # `X86.Choice` is `Choice` in Heather; a type under another (`X86.Sem.Env`) is
            # `Sem_Env` or `Sem::Env`, which no constructor is spelled as
            if len(parts) == 2 and parts[0] == 'X86' or len(parts) == 1:
                table.setdefault(parts[-1], d['module'])
    with open(out, 'w') as f:
        json.dump(table, f, indent=0, sort_keys=True)
        f.write('\n')
    print(f'{len(table)} type names', file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv)
