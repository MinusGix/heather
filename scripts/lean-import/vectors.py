#!/usr/bin/env python3
# Copyright 2026 The Heather Authors
# SPDX-License-Identifier: Apache-2.0
"""Writes the copy's spelling for each Lean name a vector generator printed.

A generator under lib/x86/evidence/lean prints `⟦c:X86.Quirk.amdApic⟧` where
the Heather text names a constructor of the model and `⟦d:X86.Feature.sse3⟧`
where it names a definition. This pass, on standard input to standard
output, puts the name the importer gave it there: a constructor as
`Type::Constructor` (names.json has the constructor's name; qualified, so
that the test module need not know which types share one, unless the name
already carries its type's, as `FloatException_Invalid`; a structure's
`mk` as the type's name), a definition by the importer's path rule
(`Feature::sse3`). A constructor the importer has
not named yet is an error, not a guess.
"""
import json
import os
import re
import sys

sys.dont_write_bytecode = True

from translate import heather_path  # noqa: E402


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'names.json')) as f:
        names = json.load(f)
    missing = set()

    def spell(m):
        sort, cname = m.group(1), m.group(2)
        if sort == 'd':
            return heather_path(names, cname)
        if cname not in names:
            if cname.endswith('.mk'):
                # a structure is built by its type's name
                return heather_path(names, cname[:-len('.mk')])
            missing.add(cname)
            return m.group(0)
        owner = heather_path(names, cname.rsplit('.', 1)[0])
        if names[cname].startswith(owner.rsplit('::', 1)[-1] + '_'):
            # already spelled with its type's name (`FloatException_Invalid`)
            return names[cname]
        return owner + '::' + names[cname]

    text = re.sub(r'⟦([cd]):([^⟧]+)⟧', spell, sys.stdin.read())
    if missing:
        sys.exit('vectors.py: the importer has named no constructor ' + ', '.join(sorted(missing)))
    if '⟦' in text:
        sys.exit('vectors.py: a name is left that is neither ⟦c:…⟧ nor ⟦d:…⟧')
    sys.stdout.write(text)


if __name__ == '__main__':
    main()
