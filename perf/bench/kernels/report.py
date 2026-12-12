"""Render one completed run. No network, chart library or browser required."""
import csv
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


titles = {
    "distance": ("Levenshtein · independent pairs", "Pattern × text length. Myers builds the masks on every call. Row methods use Wagner–Fischer."),
    "scan": ("Levenshtein · one pattern", "128 texts share one pattern. Only H rebuild pays for setup. C fixed assumes 256 table entries."),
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
@media(max-width:660px){body{font-size:14px}.row{grid-template-columns:95px 1fr 77px}.row small{grid-column:2/4}}
</style><body><strong>HEATHER &nbsp; / &nbsp; NATIVE CODE</strong><h1>Levenshtein and CRC32</h1>""",
        f"<small>{escape(' · '.join(environment))}</small>",
        """<p>Lower is faster. Bars show median nanoseconds per call. Dark lines cover the middle 50% of samples.
Green marks Heather, orange disables optimization, and blue marks external implementations. Each input size has its own scale. Expand a row to compare methods.</p>"""]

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
html.append("<p>Generated by <code>scripts/bench-native --kernels</code>. Inputs checked before timing. "
            "Times include the call boundary. Certified sizes exclude the shim and start code.</p></body></html>")
(work / "report.html").write_text("\n".join(html))
