# load: the run could not load its files

A failure of the run, not of a file's contents; nothing was checked, and
the exit code is 2.

- `load/unreadable`: a file or directory cannot be read.
- `load/no-modules`: a directory named on the command line has no `.hthr` files.
- `load/module-not-found`: an `import` names a module no search directory
  holds. Pass the directory with `-L <dir>`; by default `lib/std` and `lib`
  under the current directory are searched.
- `load/ambiguous-module`: two search directories hold the module; remove
  one copy or drop one `-L`.
- `load/duplicate-module`: two files of one closure have the same stem;
  a module is named by its stem, so rename one.
- `load/bad-module-name`: a file whose stem is not an identifier.
- `load/import-cycle`: modules that import each other; the message prints
  the cycle.

Design: `docs/language/modules-design.md` §3.
