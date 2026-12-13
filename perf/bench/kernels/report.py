"""Render one completed run. No network, chart library or browser required."""
import csv
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from html import escape
from pathlib import Path
from statistics import quantiles

work = Path(sys.argv[1])
environment = (work / "environment.txt").read_text().splitlines()
print(" · ".join(environment))
print("Median ns/call. H = Heather. The last column is no-opt / Heather.")

# Compare the certified bytes themselves. Identical lengths alone are insufficient.
def code(name):
    lines = (work / (name + ".s")).read_text().splitlines()
    body = bytes(int(x, 16) for line in lines if line.strip().startswith(".byte ")
                 for x in line.strip()[6:].split(","))
    if not body:
        raise ValueError(f"No routine bytes in {name}.s")
    return body


# Use the linked code, including the System V entry shims. Heather's
# assembly files spell the certified part as .byte directives.
def disassembly(binary, symbol):
    text = subprocess.check_output(
        ["objdump", "-d", "-M", "intel", "--no-show-raw-insn", "--disassemble=" + symbol, binary],
        text=True)
    rows = []
    for line in text.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(.+)", line)
        if match:
            address, instruction = match.groups()
            # Symbol offsets duplicate the target address and eat a column.
            instruction = escape(instruction.split(" <", 1)[0].rstrip())
            if instruction.startswith(("j", "call", "ret")):
                instruction = f"<b>{instruction}</b>"
            rows.append(f"<span>{address}</span>  {instruction}")
    return "\n".join(rows)


def assembly_section(binary):
    if not binary.is_file() or not shutil.which("objdump"):
        return ""
    pairs = [
        ("Scan · explicit complemented mask", "opt_scan", "c_scan_keep"),
        ("Scan · explicit carry mask", "opt_scan", "c_scan_carry"),
        ("Scan · same source recurrence", "opt_scan", "c_scan"),
        ("Scan · C assumes 256 entries", "opt_scan", "c_scan_fixed"),
        ("Build masks", "opt_masks", "c_masks"),
        ("Distance · original Myers", "opt_distance", "c_distance"),
        ("Distance · explicit carry mask", "opt_distance", "c_distance_carry"),
        ("Distance · one row", "opt_row", "c_row"),
        ("CRC32 · update", "opt_crc_update", "c_crc_update"),
        ("CRC32 · build table", "opt_crc_table", "c_crc_table"),
        ("CRC32 · setup and update", "opt_crc32", "c_crc32"),
    ]
    symbols = dict.fromkeys(name for _, left, right in pairs for name in (left, right))
    try:
        listings = {name: disassembly(binary, name) for name in symbols}
    except (OSError, subprocess.CalledProcessError) as err:
        print(f"Skipping disassembly ({err})", file=sys.stderr)
        return ""
    sections = []
    for title, left, right in pairs:
        if not listings[left] or not listings[right]:
            continue
        panes = "".join(f"<div><code>{name}</code><pre tabindex='0'>{listings[name]}</pre></div>" for name in (left, right))
        sections.append(f"<details{' open' if not sections else ''}><summary>{title}</summary>"
                        f"<div class='assembly'>{panes}</div></details>")
    if not sections:
        return ""
    return """<section id="assembly"><h2>Generated x86-64</h2>
<p>Intel syntax from the linked benchmark. Heather includes the System V shim.
Branches, calls and returns are highlighted. Scroll each listing independently.</p>""" + "".join(sections) + "</section>"


titles = {
    "distance": ("Levenshtein · independent pairs", "Pattern × text length. Myers builds the masks on every call. C carry spells out the optimized recurrence. Row methods use Wagner–Fischer."),
    "scan": ("Levenshtein · one pattern", "128 texts share one pattern. Only H rebuild pays for setup. C scan and C fixed use the original recurrence. C fixed assumes 256 entries. C keep complements the mask explicitly. C carry also spells out the two word rules."),
    "crc32": ("CRC32 · seeded messages", "Heather, no-opt and C table rebuild on every call. Reuse skips preparation. zlib uses its own public API."),
}
samples = defaultdict(lambda: defaultdict(list))
with (work / "samples.tsv").open() as f:
    for r in csv.DictReader(f, delimiter="\t"):
        key = r["workload"], int(r["m"]), int(r["n"])
        samples[key][r["method"]].append(int(r["elapsed_ns"]) / int(r["calls"]))

html = ["""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Heather · Native benchmarks</title>
<style>
*{box-sizing:border-box}body{max-width:940px;margin:3em auto;padding:0 1em;background:#f6f7f4;color:#193335;
font:16px/1.5 system-ui,sans-serif;font-variant-numeric:tabular-nums}h1,h2{letter-spacing:-.04em;line-height:1.2}
h1{font-size:2.4em;margin:8px 0}h2{margin:0}p{margin:.7em 0 1em;color:#465b61}small{color:#506061}
section{background:white;border:1px solid #dce2df;border-radius:14px;padding:1.25em;margin:1.5em 0;break-inside:avoid}
details{border-top:1px solid #e6eae7;padding:.6em 0}summary{cursor:pointer;font-weight:600}
.row{display:grid;grid-template-columns:125px 1fr 100px 170px;align-items:center;text-align:right;font-size:.9em;gap:.7em;padding:.3em 0}
.row span:first-child{text-align:left}.track{position:relative;background:#edf1f2;height:12px}
.bar,.range{display:block;height:100%;background:#647d91}.h{background:#007a65}.off{background:#c16c24}
.range{position:absolute;top:4px;min-width:2px;height:4px;background:#142e31;box-shadow:0 0 0 1px white}
.assembly{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:1em;margin-top:.75em}
.assembly pre{overflow:auto;max-height:32em;margin:.4em 0;background:#142e31;color:#f0f5f2;padding:.8em;font:13px/1.5 monospace}
.assembly span{color:#9ebdbd}.assembly b{color:#ffc588}
@media(max-width:660px){.assembly{grid-template-columns:100%}body{font-size:14px}.row{grid-template-columns:95px 1fr 77px}.row small{grid-column:2/4}}
</style><body><strong>HEATHER &nbsp; / &nbsp; NATIVE CODE</strong><h1>Levenshtein and CRC32</h1>""",
        f"<small>{escape(' · '.join(environment))}</small>",
        """<p>Lower is faster. Bars show median nanoseconds per call. Dark lines cover the middle 50% of samples.
Green marks Heather, orange disables optimization, and blue marks external implementations. Each input size has its own scale. Expand a row to compare methods.</p>"""]

assembly = assembly_section(work / "bench")
if assembly:
    html.append('<a href="#assembly">Compare Heather and C assembly ↓</a>')

with (work / "summary.tsv").open("w") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(["workload", "m", "n", "method", "samples", "p25_ns", "median_ns", "p75_ns"])
    for task, (title, description) in titles.items():
        opt, plain = code("opt_" + task), code("plain_" + task)
        same = opt == plain
        note = f"Certified {task} bytes · {len(plain)} without optimization → {len(opt)} optimized."
        if same:
            note += " Identical code. Treat timing differences as noise."
        print(f"\n{title}   {note}")
        html.append(f"<section><h2>{title}</h2><p>{description}<br>{note}</p>")
        first = True
        for (name, m, n), results in samples.items():
            if name != task:
                continue
            if first:
                print(f"{'input':>10}" + "".join(f"{method:>13}" for method in results) + "   ratio")
            stats = {}
            for method, values in results.items():
                stats[method] = quantiles(values, n=4, method="inclusive")
                writer.writerow([name, m, n, method, len(values), *(f"{v:.3f}" for v in stats[method])])
            label = f"{m}×{n}" if task != "crc32" else str(n)
            ratio = "same" if same else f"{stats['no-opt'][1] / stats['Heather'][1]:.2f}x"
            print(f"{label:>10}" + "".join(f"{mid:13.1f}" for _, mid, _ in stats.values()) + f"{ratio:>8}")
            expand = n == {"distance": 8, "scan": 512, "crc32": 64}[task]
            html.append(f'<details{" open" if expand else ""}><summary>{label} bytes · {stats["Heather"][1]:,.1f} ns in Heather</summary>')
            html.append('<div class="row"><span>Method</span><span></span>Median<small>25th–75th percentile</small></div>')
            scale = 100 / max(hi for _, _, hi in stats.values())
            for method, (lo, mid, hi) in stats.items():
                color = "h" if method.startswith("H") else "off" if method.startswith("no-opt") else ""
                html.append(f'<div class="row"><span>{escape(method)}</span><div class="track">'
                            f'<i class="bar {color}" style="width:{mid*scale:.3f}%"></i>'
                            f'<i class="range" style="left:{lo*scale:.3f}%;width:{(hi-lo)*scale:.3f}%"></i></div>'
                            f'<b>{mid:,.1f}</b><small>{lo:,.1f} – {hi:,.1f}</small></div>')
            html.append("</details>")
            first = False
        html.append("</section>")
html.append(assembly)
html.append("<p>Generated by <code>scripts/bench-native --kernels</code>. Inputs checked before timing. "
            "Times include the call boundary. Certified sizes exclude the shim and start code.</p></body></html>")
(work / "report.html").write_text("\n".join(html))
