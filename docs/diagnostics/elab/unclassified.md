# elab/unclassified

An elaboration error that no code describes yet. The message is the whole
diagnostic; nothing about it is less certain than a classified one.

Codes are assigned by `crates/elab/src/codes.rs`, mostly by a message's
opening words. When an unclassified message is common, or a script needs to
branch on it, add a rule there (with a case in its unit test) and, if the
code is new, a page in `docs/diagnostics/`; `heather explain` and its test
pick both up.
