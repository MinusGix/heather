"""Read one function and its dependencies from a single Clang JSON dump.

Clang declaration IDs are local to one invocation. Keep a seekable dump
until the requested definitions and their earlier prototypes are resolved.
A fresh dump per function would lose those links.
"""

import io
import json
import re

from compile_commands import Unsupported


class Cursor:
    """Frame the root object and its inner array. Decode values with the standard JSON reader."""

    space = re.compile(r"[ \r\n\t]*")

    def __init__(self, stream, chunk):
        self.stream = stream
        self.chunk = chunk
        self.text = ""
        self.index = self.base = 0
        self.end = False
        self.decoder = json.JSONDecoder()

    def offset(self, pos):
        # raw_decode counts Unicode characters. Seeking the dump uses bytes.
        return self.base + (pos if self.text.isascii() else len(self.text[:pos].encode("utf-8")))

    def extend(self):
        self.base = self.offset(self.index)
        self.text = self.text[self.index:]
        self.index = 0
        block = self.stream.read(max(self.chunk, len(self.text)))
        self.end = not block
        self.text += block

    def peek(self):
        while True:
            self.index = self.space.match(self.text, self.index).end()
            if self.index < len(self.text) or self.end:
                return self.text[self.index:self.index + 1]
            self.extend()

    def take(self, token):
        if self.peek() != token:
            raise Unsupported(f"expected {token!r} in Clang JSON at byte {self.offset(self.index)}")
        self.index += 1

    def value(self):
        self.peek()
        while True:
            try:
                result, stop = self.decoder.raw_decode(self.text, self.index)
            except json.JSONDecodeError:
                if self.end:
                    raise
            else:
                # A number could continue in the next chunk.
                if self.end or (stop < len(self.text) and self.text[stop] in " \r\n\t,:}]"):
                    left = self.offset(self.index)
                    self.index = stop
                    return result, left, self.offset(stop)
            self.extend()

    def elements(self, left, right):
        self.take(left)
        if self.peek() != right:
            while True:
                yield self.value()
                if self.peek() == right:
                    break
                self.take(",")
        self.take(right)


def declarations(stream, chunk):
    cursor = Cursor(stream, chunk)
    keys = set()
    for key, _, _ in cursor.elements("{", "}"):
        if not isinstance(key, str) or key in keys:
            raise Unsupported("expected unique Clang translation unit keys")
        keys.add(key)
        cursor.take(":")
        if key == "inner":
            yield from cursor.elements("[", "]")
        else:
            value, _, _ = cursor.value()
            if key == "kind" and value != "TranslationUnitDecl":
                raise Unsupported("expected a Clang translation unit")
    if cursor.peek() or not {"inner", "kind"} <= keys:
        raise Unsupported("expected one complete Clang translation unit")


class Index:
    """Index byte ranges on the first traversal. Read original nodes on demand."""

    def __init__(self, dump, *, chunk=65536):
        self.dump = dump
        self.chunk = chunk
        self.ranges = None
        self.last = None
        self.reads = 0

    def __iter__(self):
        if self.ranges is not None:
            for i in range(len(self.ranges)):
                yield self[i]
            return

        self.dump.seek(0)
        stream = io.TextIOWrapper(self.dump, encoding="utf-8", newline="")
        ranges = []
        try:
            for node, start, end in declarations(stream, self.chunk):
                ranges.append((start, end))
                yield node
        finally:
            stream.detach()
        # Keep no index from a partial or invalid parse.
        self.ranges = ranges

    def __getitem__(self, pos):
        if self.ranges is None:
            raise Unsupported("need the complete declaration index first")
        # Inventory visits a definition, tries its scalar graph, then
        # may try both memory readers. Cache only the most recent node.
        if self.last is None or pos != self.last[0]:
            self.last = None
            start, end = self.ranges[pos]
            self.dump.seek(start)
            self.last = pos, json.loads(self.dump.read(end - start))
            self.reads += 1
        return self.last[1]
