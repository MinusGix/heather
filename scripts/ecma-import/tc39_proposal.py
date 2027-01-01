"""Check a single contextual hunk from an ecma262 proposal.

Each .patch contains the relevant spec.html hunk returned by GitHub, with a final LF.
Before pinning, compare both sides with the indicated lines of spec.html
on the base and head commits. Context lines must also match the local
copy exactly. Only the comparison path gets the proposed text.
"""
import argparse
from dataclasses import dataclass
import hashlib
from pathlib import Path
import re

import draft
import source
from source import DIRECTORY
from structured import require

BASE = "40ce6f206b5669e69bf010a38267ae24a2843404"


@dataclass(frozen=True)
class Proposal:
    number: int
    head: str
    digest: str

    @property
    def path(self):
        return DIRECTORY / f"tc39-{self.number}.patch"

    def sides(self, patch):
        require(hashlib.sha256(patch).hexdigest() == self.digest, f"changed {self.path.name}")
        lines = patch.decode().splitlines(keepends=True)
        header = re.fullmatch(r"@@ -(\d+),(\d+) \+(\d+),(\d+) @@[^\n]*\n", lines[0])
        require(header and all(line[0] in " +-" for line in lines[1:]), "expected one unified diff hunk")
        old = [line[1:] for line in lines[1:] if line[0] != "+"]
        new = [line[1:] for line in lines[1:] if line[0] != "-"]
        require((len(old), len(new)) == (int(header[2]), int(header[4])), "incomplete spec.html patch")
        return "".join(old), "".join(new)

    def compare(self, text):
        before, after = self.sides(self.path.read_bytes())
        require(("\n" + text).count("\n" + before) == 1, f"#{self.number}: expected one match with context")
        return ("\n" + text).replace("\n" + before, "\n" + after, 1)[1:]


# Closed without merge. Only the ExecuteModule hunk is applied.
MODULE = Proposal(4007, "53e9e105b9d3981525834ba03764176889b7640f",
                  "94eff661b232742d9cfc7824c72c6f03df62f84cab239b15f10a2f7ae8a2761f")

RACES = Proposal(4021, "fd13c6a9ab8c472e498c2d016acdfa3515367cff",
                 "ba77edd5f07728e0ae00cb4b0c51ad371c570713dd05c633c4a298c6fad1fedb")

LENGTH = Proposal(4023, "faeb26871b246d811ef995109cc22ef51dad8911",
                  "9744f37a32ba7bf510ee3159310bf35b5436ea910fdc329d1ab3d72a815c3bae")


# Merged correction against c0a2b1aac2b8e3c7bedb67df4620cde27cf6501d.
# Only the first hunk affects the memory rules. The other deletes an index entry.
HOST = Proposal(3806, "8ef83c78d10f4fe3eb201d5c31dbbf3f5bbde0d3",
                "e699854ac480893a152497ff7b228a671e956b6d9924c77571d78af410f9e7a6")


def pins(name, earlier, release, latest):
    return {
        DIRECTORY / f"{name}-2025.html": (
            "84b38ad852ff426795fa29cebc06949027336c64",
            "525626fffc5737ad2eab8898f36e2a29189ada2d31316cc5beffeea1b4122321", earlier),
        DIRECTORY / f"{name}-2026.html": (source.REVISION, source.SPEC_SHA256, release),
        DIRECTORY / f"{name}-draft.html": (draft.REVISION, draft.SPEC_SHA256, latest),
    }


def read_pin(editions, path, raw, excerpt):
    revision, full, digest = editions[path]
    if raw is None:
        text = path.read_bytes().decode()
    else:
        require(hashlib.sha256(raw).hexdigest() == full, f"expected spec.html at tc39/ecma262@{revision}")
        text = excerpt(raw.decode(), revision)
    require(hashlib.sha256(text.encode()).hexdigest() == digest, f"changed {path.name}, check the full source")
    return text


def regenerate(description, editions, snapshot, render):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--earlier", type=Path, help="ECMAScript 2025 spec.html")
    parser.add_argument("--source", type=Path, help="ECMAScript 2026 spec.html")
    parser.add_argument("--draft", type=Path, help="spec.html at the draft pin")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    files = (args.earlier, args.source, args.draft)
    artifacts = {path: snapshot(path, file.read_bytes() if file else None)
                 for path, file in zip(editions, files, strict=True)}
    artifacts.update(render(tuple(artifacts.values())))
    for path, text in artifacts.items():
        if args.write:
            path.write_text(text, encoding="utf-8")
        else:
            require(path.read_bytes() == text.encode(), f"{path.name} is stale, review and regenerate with --write")
