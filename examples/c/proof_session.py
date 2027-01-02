"""One live proof_edit process. Export the accepted questions together."""

import os
import subprocess
import sys

from k1 import check, require
from lift_libuv import digest
from rapid import EXAMPLES, slice_proof


def questions(lines):
    if lines:
        yield from lines
    else:
        while True:
            try:
                line = input("ask> " if sys.stdin.isatty() else "")
            except EOFError:
                return
            if line.strip():
                yield line.strip()


def check_selected(folder, entry, replay):
    require(digest(folder / entry / "proof.k1") == replay["sha256"], "changed proof selection")
    for mode in ("arena", "ref"):
        r = replay[mode]
        require(r["mode"] == mode and r["entries"] == replay["arena"]["entries"] > 0
                and not (r["axioms"] or r["unfinished"] or r["dependent"]), f"incomplete {mode} replay")


def confirm(path, export, names, ref_fuel):
    """Rebuild in a new process, compare the entire export and replay all named results."""
    wire = path.with_suffix(".k1")
    standalone = check(path, wire=wire, seconds=900, arena_fuel=3_000_000_000)
    require(wire.read_bytes() == export.read_bytes(), "editor and standalone proofs differ")
    replay = slice_proof(path, wire, names, allow_partial=False, ref_fuel=ref_fuel)
    print(f"Identical exports. Both kernels checked {len(names)} claims.", flush=True)
    return dict(source_sha256=digest(path), wire_sha256=digest(wire), full=standalone, replay=replay)


class Session:
    def __init__(self, template):
        self.template = template
        self.folder = template.parent
        self.log = self.folder / "diagnostics.txt"
        self.export = self.folder / "export"
        self.submitted = 0
        self.rejected = 0

    def __enter__(self):
        cmd = ["scripts/capped", EXAMPLES / "proof_edit", self.template,
               "--out", self.export, "--only", self.template]
        with self.log.open("xb") as stderr:
            self.editor = subprocess.Popen(cmd, env={**os.environ, "CPU_SECONDS": "1800"},
                                           stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                           text=True, encoding="utf8", stderr=stderr)
        return self

    def response(self):
        line = self.editor.stdout.readline()
        require(line, f"editor closed early, see {self.log}")
        return line.rstrip("\n").split("\t")

    def open(self):
        state, slots, elapsed = self.response()
        require(state == "ready" and int(slots) > 0, state)
        return dict(imports=int(slots), startup_us=int(elapsed))

    def submit(self, path):
        """Send the path of one complete module, without changing the import graph."""
        require("\n" not in str(path) and "\r" not in str(path), "unexpected line break in path")
        start = self.log.stat().st_size
        self.editor.stdin.write(str(path) + "\n")
        self.editor.stdin.flush()
        self.submitted += 1
        state, index, *details = self.response()
        require(int(index) == self.submitted, "wrong edit number")
        row = dict(index=self.submitted, status=state)
        if state == "checked":
            require(len(details) == 2 and int(details[0]) > 0, details)
            row.update(slots=int(details[0]), microseconds=int(details[1]))
        else:
            self.rejected += 1
            with self.log.open("rb") as log:
                log.seek(start)
                error = log.read().decode()
            require(state == "rejected" and not details and error.startswith(str(path) + ": "), error)
            row["error"] = error[len(str(path)) + 2:].strip()
        return row

    def __exit__(self, exc_type, exc_value, traceback):
        try:
            self.editor.stdin.close()
            code = self.editor.wait()
        finally:
            self.editor.stdout.close()
            if self.editor.poll() is None:
                self.editor.terminate()
                self.editor.wait()
        if exc_type is None:
            tail = f"{self.rejected} buffers rejected\n"
            require((code == 0 and not self.rejected)
                    or (code == 1 and self.rejected and self.log.read_text().endswith(tail)),
                    f"unexpected proof_edit status {code}, see {self.log}")

    def save(self, text):
        self.template.write_text(text)
        row = self.submit(self.template)
        require(row["status"] == "checked", f"combined check failed, see {self.log}")
        wire = self.export / f"{row['index']}.k1"
        require(wire.is_file(), "missing combined export")
        return row, wire
