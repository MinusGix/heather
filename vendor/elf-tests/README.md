# ELF64 structural test corpus, vendored and synthetic

External permissively licensed ELF64 fixtures and deterministic synthetic edge-case/malformed
binaries used to hillclimb Heather's general ELF64 structural parser
([`lib/native/elf/parse.hthr`](../../lib/native/elf/parse.hthr)) via
[`crates/k1-cli/tests/elf_corpus.rs`](../../crates/k1-cli/tests/elf_corpus.rs).

Nothing in this directory is in Heather's trusted base or embedded into `heather` binaries;
it is test data only. Full verbatim upstream licence notices are collected in [`LICENSE`](LICENSE).

## Sources and licences

| Directory | Upstream source | Commit | Licence | Fixtures |
| --- | --- | --- | --- | --- |
| `upstream/goblin/` | <https://github.com/m4b/goblin> (`tests/bins/elf/`) | `2d6ad8f4e7cbe147a820cc18c1e9dd6dddc4c7ad` | MIT | 4 (3 valid ELF64, 1 ELF32 negative control) |
| `upstream/rust-elf/` | <https://github.com/cole14/rust-elf> (`sample-objects/`) | `5702acc510d616aff43bfe37b0d0764d2cba899a` | MIT OR Apache-2.0 | 4 (4 valid ELF64: x86-64, stripped `.so`, AArch64, RISC-V) |
| `upstream/golang/` | <https://github.com/golang/go> (`src/debug/elf/testdata/`) | `d8a24c1c9c551029d7e96bede05c9824b3d5a9aa` | BSD-3-Clause | 9 (7 valid ELF64 across x86-64/AArch64/RISC-V/OpenBSD/compressed, 1 ELF32 + 1 big-endian s390x negative controls) |
| `synthetic/valid/` | Heather (`generate_edge_cases.py`) | in-tree | MIT OR Apache-2.0 | 13 (header-only, minimal `ET_EXEC`, static PIE `ET_DYN`, `ET_REL` with 64 KiB `SHT_NOBITS` + `SHT_RELA`, extended strides, `EI_OSABI=3` + `PT_NULL`/`PT_NOTE`, RWX `PT_LOAD`, `SHN_XINDEX` + `SHT_SYMTAB_SHNDX`, `SHT_GROUP` COMDAT, 4-byte & 8-byte aligned `SHT_NOTE`/`PT_NOTE`, AArch64 `ET_REL`, AArch64 64 KiB PIE, RISC-V 64 `ET_EXEC`) |
| `synthetic/malformed/` | Heather (`generate_edge_cases.py`) | in-tree | MIT OR Apache-2.0 | 38 (25 Layer 1 malformed hitting every code `1..=15` including `SHN_XINDEX` OOB and `u64` wraparound traps + 13 Layer 2 deep-malformed hitting every code `16..=25`) |

Total: **68 fixtures** (27 valid ELF64-LE binaries, 41 expected-reject fixtures).

## Structured manifest and error codes

[`manifest.json`](manifest.json) lists every fixture with its relative `path`, `origin`,
`license`, `expected_valid`, `expected_error` (Layer 1 `validate_elf64_u64`),
`expected_deep_error` (Layer 2 `validate_elf64_deep_u64`, matching `Elf::Raw::ERR_*` in
`lib/native/elf/parse.hthr`), `expected_e_type`, `expected_e_machine`, `expected_phnum`,
`expected_shnum`, and human-readable `notes`:

| Code | Constant | Meaning |
| --- | --- | --- |
| `0` | `ERR_OK` | Valid ELF64 little-endian file (Layer 1 / Layer 2) |
| `1` | `ERR_TRUNCATED_HEADER` | File shorter than 64 bytes |
| `2` | `ERR_BAD_MAGIC` | `e_ident[0..4]` is not `0x7f 'E' 'L' 'F'` |
| `3` | `ERR_BAD_CLASS` | `e_ident[EI_CLASS] != ELFCLASS64 (2)` |
| `4` | `ERR_BAD_DATA` | `e_ident[EI_DATA] != ELFDATA2LSB (1)` |
| `5` | `ERR_BAD_VERSION` | `e_ident[EI_VERSION] != 1` or `e_version != 1` |
| `6` | `ERR_BAD_EHSIZE` | `e_ehsize < 64` |
| `7` | `ERR_BAD_PHENTSIZE` | `e_phnum > 0` and `e_phentsize < 56` |
| `8` | `ERR_PHDR_TABLE_OOB` | `e_phnum > 0` and `e_phoff + e_phnum * e_phentsize > file_len` |
| `9` | `ERR_BAD_SHENTSIZE` | `e_shnum > 0` and `e_shentsize < 64` |
| `10` | `ERR_SHDR_TABLE_OOB` | `e_shnum > 0` and `e_shoff + e_shnum * e_shentsize > file_len` |
| `11` | `ERR_BAD_SHSTRNDX` | `e_shstrndx` invalid (`>= e_shnum`, or `SHN_XINDEX` with `e_shnum == 0` or `shdr[0].sh_link >= e_shnum`) |
| `12` | `ERR_BAD_PT_LOAD` | Invalid `PT_LOAD` (`p_filesz > p_memsz`, OOB, non-pow2 `p_align > 1`, or `p_offset % p_align != p_vaddr % p_align`) |
| `13` | `ERR_BAD_PHDR_OOB` | Non-`PT_NULL`, non-`PT_LOAD` program header with `p_filesz > 0` extending past EOF |
| `14` | `ERR_BAD_SHDR_ALIGN` | Section `sh_addralign > 1` is not a power of two |
| `15` | `ERR_BAD_SHDR_OOB` | Non-`SHT_NULL`, non-`SHT_NOBITS` section with `sh_offset + sh_size > file_len` |
| `16` | `ERR_BAD_SYMTAB_SIZE` | `SHT_SYMTAB`/`SHT_DYNSYM` has `sh_entsize < 24` or `sh_size % sh_entsize != 0` |
| `17` | `ERR_BAD_SYMTAB_LINK` | `SHT_SYMTAB`/`SHT_DYNSYM` has `sh_link >= e_shnum`, `sh_info > sym_count`, or linked section is not `SHT_STRTAB` |
| `18` | `ERR_BAD_SYM_NAME` | Symbol `st_name` is out of bounds or not NUL-terminated inside its linked `SHT_STRTAB` |
| `19` | `ERR_BAD_RELA_SIZE` | `SHT_RELA` has `sh_entsize < 24` or `sh_size % sh_entsize != 0` |
| `20` | `ERR_BAD_RELA_LINK` | `SHT_RELA` has invalid `sh_info` or non-empty `sh_link` not referencing a valid `SHT_SYMTAB`/`SHT_DYNSYM` |
| `21` | `ERR_BAD_RELA_SYM` | `SHT_RELA` entry references symbol index `>= sym_count` |
| `22` | `ERR_BAD_DYNAMIC` | `SHT_DYNAMIC`/`PT_DYNAMIC` has bad entry size/bounds or invalid linked `SHT_STRTAB` |
| `23` | `ERR_BAD_SHNDX` | `SHT_SYMTAB_SHNDX` has bad `sh_entsize`/`sh_size`/bounds, bad `sh_link`, or entry count `!= sym_count` |
| `24` | `ERR_BAD_NOTE` | `SHT_NOTE`/`PT_NOTE` out of bounds or contains truncated/malformed gABI note record |
| `25` | `ERR_BAD_GROUP` | `SHT_GROUP` has bad `sh_entsize`/`sh_size`/bounds, bad `sh_link`, or member index `>= e_shnum` |

## Regenerating synthetic fixtures

```sh
python3 vendor/elf-tests/generate_edge_cases.py
```

Upstream binaries under `upstream/` are kept verbatim without modification.
