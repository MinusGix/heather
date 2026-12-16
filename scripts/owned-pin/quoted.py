"""Regenerate the linked quoted-literal reader's source proof."""

import sys

sys.dont_write_bytecode = True
from generate import generate


if __name__ == "__main__":
    generate("lib/lang/lexer/lexer_quoted.hthr", "lex_quoted", "quoted_pin_")
