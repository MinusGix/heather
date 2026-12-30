"""Check the existing byte copy with CN, including a failing postcondition control."""

import os
from pathlib import Path
import subprocess

CONTRACT = """/*@ requires take free = each (integer j; 0 <= j && j < n) {W(array_shift(to, j))};
             take before = each (integer j; 0 <= j && j < n) {RW(array_shift(from, j))};
    ensures take copied = each (integer j; 0 <= j && j < n) {RW(array_shift(to, j))};
            take after = each (integer j; 0 <= j && j < n) {RW(array_shift(from, j))};
            after == before;
            each (integer j; 0 <= j && j < n) {copied[j] == before[j]};
@*/"""

INVARIANT = """/*@ inv take space = each (integer j; i <= j && j < n) {W(array_shift(to, j))};
            take prefix = each (integer j; 0 <= j && j < i) {RW(array_shift(to, j))};
            take input = each (integer j; 0 <= j && j < n) {RW(array_shift(from, j))};
            input == before;
            each (integer j; 0 <= j && j < i) {prefix[j] == before[j]};
            0 <= i;
            i <= n;
            {to} unchanged;
            {from} unchanged;
            {n} unchanged; @*/"""

PROOF = """/*@ focus W<unsigned char>, i; @*/
        /*@ focus RW<unsigned char>, i; @*/
        /*@ instantiate i; @*/"""


def annotated(source):
    prefix, body = source.read_text().split(" {")
    loop, assignment = body.split("i++) ")
    store, end = assignment.split(";")
    if store != "to[i] = from[i]" or end.strip() != "}":
        raise ValueError("review the loop before placing annotations")
    # CN accepts the focus commands inside a compound statement. Compare
    # the resulting function with the original in Rocq before accepting it.
    return (f"{prefix}\n{CONTRACT}\n{{{loop}i++)\n    {INVARIANT}\n    {{\n"
            f"        {PROOF}\n        {store};\n    }}{end}")


def verify(source, directory):
    candidate = Path(directory) / "annotated.c"
    code = annotated(source)
    candidate.write_text(code)
    cn = os.environ.get("CN", "cn")
    subprocess.run([cn, "verify", candidate.name], cwd=directory, check=True, timeout=90)
    wrong = candidate.with_name("wrong.c")
    wrong.write_text(code.replace("to[i] = from[i];", "to[i] = 0;"))
    bad = subprocess.run([cn, "verify", wrong.name], text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, cwd=directory, timeout=90)
    if (bad.returncode != 1 or "Unprovable constraint" not in bad.stdout
            or "prefix[j] == before[j]" not in bad.stdout):
        raise RuntimeError("expected the altered store to violate the copy invariant\n" + bad.stdout)
    print("CN rejected a zero store at the copied-prefix invariant", flush=True)
    return candidate.resolve()
