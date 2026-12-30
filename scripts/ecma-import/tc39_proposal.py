"""Check a single contextual hunk from an unmerged ecma262 proposal.

Each .patch is the spec.html hunk returned by GitHub, with a final LF.
Before pinning, compare both sides with the indicated lines of spec.html
on the base and head commits. Context lines must also match the local
copy exactly. Only the comparison path gets the proposed text.
"""
from dataclasses import dataclass
import hashlib
import re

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


RACES = Proposal(4021, "fd13c6a9ab8c472e498c2d016acdfa3515367cff",
                 "ba77edd5f07728e0ae00cb4b0c51ad371c570713dd05c633c4a298c6fad1fedb")
