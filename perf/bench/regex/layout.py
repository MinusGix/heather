"""Turn the four checked eval results into arrays for the local C++ driver."""
import json
from pathlib import Path
import sys

out = Path(sys.argv[1])
for name in ("ident", "refname"):
    for field in ("classes", "flat"):
        key = f"{name}_{field}"
        words = json.loads((out / f"{key}.json").read_text())
        if not isinstance(words, list) or not words or not all(
            type(word) is int and 0 <= word < 2**64 for word in words
        ):
            raise ValueError(f"expected a nonempty list of u64 for {key}")
        if field == "classes" and len(words) != 256:
            raise ValueError(f"expected one entry per byte for {key}")
        print(f"constexpr uint64_t {key}[] = {{", ", ".join(map(str, words)), "};")
