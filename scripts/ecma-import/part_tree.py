"""Check the actual node selected in each structured DeclarationPart step."""
import part_grammar as g
from part_model import CASES, read
from parameter_tree import nonterminal
from structured import block, require, unwrap
import syntax_trees


def collect(found, name, head, obj):
    syntax_trees.collect(g, found, name, head, obj)


def witness(rule, alt, parsed, prose=()):
    require(not prose, "expected structured DeclarationPart steps")
    branch, _ = read(rule)
    step, = block(parsed["body"])
    child = nonterminal(unwrap(step, "ReturnStep")["expr"])
    require(alt == branch.alt and alt.children == (child,) and child in CASES, "wrong declaration child")
    label = f"esmeta_part_{alt.node}_{alt.index}_{alt.sub}"
    return (f"// {alt.target}\ntheorem {label}(x: Names::{child}):\n"
            f"    {branch.name}(x) = {CASES[child]}(x)\n{{ Refl() }}")
