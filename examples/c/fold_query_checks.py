"""Replay live recurrence questions, including a changed source and wrong carry."""

import json
import re
import subprocess
import sys

from field_checks import refuses
from fold_ask import snapshot
from k1 import HERE, require
from proof_session import check_selected


def ask(folder, out, queries):
    args = [sys.executable, HERE / "fold_ask.py", folder, "--out", out]
    proc = subprocess.run(args, input="\n".join(queries) + "\n", capture_output=True, text=True)
    require(proc.returncode == 1, proc.stdout + proc.stderr)
    report = json.loads((out / "report.json").read_bytes())
    check_selected(out, "answers", report["replay"])
    rows = report["questions"]
    require([row["query"] for row in rows] == list(queries), rows)
    roots = []
    for row, expected in zip(rows, queries.values()):
        if isinstance(expected, str):
            require(row["status"] == expected and "witness" not in row, row)
        else:
            xs, actual, proposed = expected
            require(row["status"] == "refuted" and row["witness"] == dict(xs=xs, actual=actual, proposed=proposed), row)
        if row["status"] in ("proved", "refuted"):
            roots.append(row["root"])
        else:
            require("root" not in row, row)
    require(roots == report["replay"]["roots"], roots)
    return rows


def exercise(tmp):
    score = tmp / "score-questions"
    different_loop = tmp / "different.c"
    different_loop.write_text((HERE / "syntax/score.c").read_text().replace("33", "32").replace("j++", "j += 2"))
    rows = ask(tmp / "score0", score, {
        "7, acc * 33 + x": "proved",
        "8, acc * 33 + x": ([], 7, 8),
        "7, (acc + x) * 33": ([1], 232, 264),
        "7, 231 + x": ([0, 0], 7623, 231),
        "7, acc * 33 + x + ((x | 255) - 255)": "unproved",
        "7, acc / x": "invalid",
        "7, (x | 0) + acc * 33 - (x ^ x)": "proved",
        "7, 32 * acc + (x + acc)": "proved",
        f"replace {HERE / 'syntax/rearranged.c'}": "proved",
        f"replace {HERE / 'syntax/weighted.c'}": ([1], 232, 264),
        f"replace {different_loop}": "unproved",
        "7, x + 33 * acc": "proved",
    })
    require("increment the index by one" in rows[-2]["reason"], rows[-2]["reason"])
    for row in rows[-4:-1]:
        info = row["replacement"]
        require(info["function"] == "score" and info["contract"]["inferred"], info)
        require(len(info["copies"]) == 2, info)
    ask(tmp / "sum-fold", tmp / "sum-questions", {
        "0, x": ([1, 0], 1, 0),
        "0, acc - x": ([1], 1, 2 ** 64 - 1),
        "0, acc * acc + x": ([2, 0], 2, 4),
        "0, x + acc": "proved",
    })
    out = tmp / "mix-questions"
    rows = ask(tmp / "fnv1a-linux", out, {
        "0xcbf29ce484222325, 0x100000001b4 * (acc ^ x)": ([0], 12638153115695167455, 8887390081332271876),
        "0xcbf29ce484222326, (acc ^ x) * 0x100000001b3": ([], 14695981039346656037, 14695981039346656038),
        "0xcbf29ce484222325, 0x100000001b3 * (acc ^ x)": "proved",
    })
    original = (out / rows[0]["file"]).read_text()
    bad = re.sub(r"(Digits::Row::mk\(\[[^\]]*\], \[)\d+", r"\g<1>16", original, count=1)
    require(bad != original, "missing multiplication row")
    refuses(out / "wrong_carry.hthr", bad, "counter")
    # Recheck integrity without modifying the original source or its proof.
    stale = tmp / "stale"
    stale.mkdir()
    for path in ["receipt.json", "expanded.i"]:
        (stale / path).write_bytes((tmp / "score0" / path).read_bytes())
    with (stale / "expanded.i").open("ab") as f:
        f.write(b"\n")
    try:
        snapshot(stale)
    except RuntimeError as exc:
        require(str(exc) == "changed preprocessed input", exc)
    else:
        raise RuntimeError("opened a changed expansion")
    print("Checked fold proofs and counterexamples, refused a false carry and a changed expansion.")
