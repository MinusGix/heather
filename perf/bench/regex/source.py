"""Make a second rebar fixture from local lexer sources, including comments."""
import hashlib
from pathlib import Path
import re
import sys

files = sorted(Path("lib/lang/lexer").glob("*.hthr"))
words = [word for path in files for word in re.findall(rb"[A-Za-z0-9_]+", path.read_bytes())]
if not words:
    sys.exit("no lexer source words")
haystack = b"\n".join(words) + b"\n"
count = sum(re.fullmatch(rb"[a-z_][a-z0-9_]*", word) is not None for word in words)
print(f"lexer words: {count}/{len(words)}, sha256 {hashlib.sha256(haystack).hexdigest()}",
      file=sys.stderr)
out = Path(sys.argv[1])
(out / "haystacks").mkdir(exist_ok=True)
(out / "haystacks/words.txt").write_bytes(haystack)
(out / "definitions/source.toml").write_text(f"""[[bench]]
name = "lexer-words"
model = "grep"
regex = '^[a-z_][a-z0-9_]*$'
haystack = {{ path = "words.txt" }}
count = {count}
engines = ["heather/embedded", "heather/generic", "re2/fullmatch"]
""")
