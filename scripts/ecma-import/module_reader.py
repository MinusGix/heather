"""Shared steps of the two recursive Source Text Module methods."""
from contextlib import contextmanager


@contextmanager
def loop(r, kind, seq):
    outer = r.bound.copy()
    entry = r.bind_between("For each " + kind + " ", f" of {seq}, do")
    yield entry
    r.bound = outer


def imported(r, before, m, entry, depth):
    r.expect(f"Assert: {entry}.[[ModuleRequest]] is not *null*.", depth)
    target = r.bind(f"GetImportedModule({m}, {entry}.[[ModuleRequest]])", depth)
    before[r.index] = {entry: "RequestedExport"}
    return target
