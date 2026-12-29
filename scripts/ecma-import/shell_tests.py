"""Run pinned Test262 scripts on a script shell.

A fresh process per file and mode isolates globals. The hash covers the
ordered file names, harness and test bodies before any file is executed.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from source import TARGET

REVISION = "3bdf15a6e251c469fea90cc613486b84272785a7"
LOGICAL = "test/language/expressions/logical-assignment"
SIMPLE = "test/language/expressions/assignment"
ANNEX = "test/annexB/language/expressions/logical-assignment"
TYPEOF = "test/language/expressions/typeof"
WEB_TYPEOF = "test/annexB/language/expressions/typeof"
DATE = "test/built-ins/Date/prototype/Symbol.toPrimitive"
ACCESS = "test/language/expressions/property-accessors"
PINS = {
    LOGICAL: "7d2e875def8df27d91577923d3187042e8cac9a7fca27a1e4bd56104b7e70a66",
    SIMPLE: "ee634783f211641faa1e87d85561f7c7d666b58c30973ac0181ae9ee652a392b",
    ANNEX: "84d0a37cf6bd000093444c959d85679a8121ccfb07d7a6968f0c45d9855f3aa9",
    TYPEOF: "5d95d5e840542e3c793ef1f7018131acdedcc909ecaf0ddd53b17dbcdc025300",
    WEB_TYPEOF: "83c17e3448ab9e489417efb3953a66da32a13605687c059fc76526d37e6c54f6",
    DATE: "af2beaaef0d975d00ba652ef226b6a2c8062efc3781d2288a108568f2e8a5631",
    ACCESS: "673f12f5ab0d2069eb84b78936df4331a8569da7a5cdf1c053acb731666edb50",
}
LABELS = {LOGICAL: "logical assignment", SIMPLE: "simple assignment", ANNEX: "Annex B logical assignment",
          TYPEOF: "typeof", WEB_TYPEOF: "Annex B typeof",
          DATE: "Date.prototype[Symbol.toPrimitive]", ACCESS: "property accessors"}
GROUPS = {"assignment": (LOGICAL, SIMPLE), "typeof": (TYPEOF,), "keys": (DATE, ACCESS)}
ANNEX_GROUPS = {"assignment": ANNEX, "typeof": WEB_TYPEOF}
# Use the shell's own IsHTMLDDA object, if it provides one. A JS object
# with a valueOf or toString method would not have the required behaviour.
WEB = """var $262 = {IsHTMLDDA: createIsHTMLDDA()};"""


def inputs(root, folder):
    tests = sorted((root / folder).glob("*.js"))
    helpers = ["sta.js", "assert.js"]
    if folder in (SIMPLE, DATE):
        helpers.append("propertyHelper.js")
    paths = [root / "harness" / name for name in helpers] + tests
    digest = hashlib.sha256()
    data = []
    for path in paths:
        raw = path.read_bytes()
        digest.update(path.relative_to(root).as_posix().encode() + b"\0" + raw + b"\0")
        data.append(raw.decode("utf-8"))
    if digest.hexdigest() != PINS[folder]:
        raise ValueError(f"expected unmodified {folder} and harness files at Test262 {REVISION}")
    # Shells run files as scripts, Node usually wraps a file in a module.
    # Install the harness as a global script in both cases.
    scripts = {name: "(0, eval)(" + json.dumps(code) + ");\n" for name, code in zip(helpers, data)}
    if folder in (ANNEX, WEB_TYPEOF):
        scripts["web"] = "(0, eval)(" + json.dumps(WEB) + ");\n"
    return scripts, dict(zip((p.name for p in tests), data[len(helpers):], strict=True))


def shell(engine, file):
    r = subprocess.run([engine, str(file)], capture_output=True, text=True, timeout=20)
    if r.returncode:
        raise ValueError(f"{engine} exited {r.returncode} running {file.name}: {(r.stderr or r.stdout)[:600]}")
    return r.stdout.strip()


def test_source(source, strict):
    """The only negatives in this selection are parse-time SyntaxErrors.
    $DONOTEVALUATE would throw a different value if execution started.
    An indirect eval keeps the harness out of the test's strict scope.
    """
    negative = "negative:\n  phase: parse\n  type: SyntaxError" in source
    if ("negative:" in source) != negative or (negative and "$DONOTEVALUATE();" not in source):
        raise ValueError("unrecognized negative test")
    program = json.dumps(('"use strict";\n' if strict else "") + source)
    return f"""
(function () {{
  const write = typeof print === "function" ? print : console.log;
  try {{
    (0, eval)({program});
    write({"'expected a parse error'" if negative else "'ok'"});
  }} catch (error) {{
    write({"error instanceof SyntaxError ? 'ok' : " if negative else ""}String(error));
  }}
}})();
"""


def modes(source):
    flags = re.findall(r"^flags: (.+)$", source, re.M)
    if flags == ["[onlyStrict]"]:
        return [True]
    if flags == ["[noStrict]"]:
        return [False]
    if flags not in ([], ["[generated]"]):
        raise ValueError(f"unrecognized flags {flags}")
    return [False, True]


def run_group(engine, folder, scripts, tests):
    harness = scripts["sta.js"] + scripts["assert.js"] + scripts.get("web", "")
    failed = defaultdict(list)
    count = 0
    with TemporaryDirectory(dir=TARGET) as directory:
        for name, source in tests.items():
            includes = re.findall(r"^includes: (.+)$", source, re.M)
            if includes not in ([], ["[propertyHelper.js]"]):
                raise ValueError(f"unrecognized harness options in {name}")
            extra = scripts["propertyHelper.js"] if includes else ""
            for strict in modes(source):
                path = Path(directory) / name
                path.write_text(harness + extra + test_source(source, strict), encoding="utf-8")
                result = shell(engine, path)
                count += 1
                if result != "ok":
                    failed[name, result].append("strict" if strict else "sloppy")
    failures = sum(map(len, failed.values()))
    label = LABELS[folder]
    print(f"{engine} Test262 {label}: {count - failures}/{count} runs passed across {len(tests)} files", flush=True)
    for (name, message), variants in failed.items():
        print(f"  FAIL {name} ({', '.join(variants)}): {message}", flush=True)
    return failures


def run_tests(engine, root, folders=(LOGICAL, SIMPLE)):
    groups = [(folder, *inputs(root, folder)) for folder in folders]
    return sum(run_group(engine, *group) for group in groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help=f"Test262 checkout at {REVISION}")
    parser.add_argument("--engine", default="node", help="script shell (default node)")
    parser.add_argument("--group", required=True, choices=GROUPS)
    parser.add_argument("--annex-b", action="store_true", help="include tests requiring createIsHTMLDDA")
    args = parser.parse_args()
    core, web = GROUPS[args.group], ANNEX_GROUPS.get(args.group)
    if args.annex_b and not web:
        parser.error("no Annex B tests for this group")
    try:
        TARGET.mkdir(parents=True, exist_ok=True)
        if run_tests(args.engine, args.root, (*core, web) if args.annex_b else core):
            sys.exit("Test262 failures above.")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
