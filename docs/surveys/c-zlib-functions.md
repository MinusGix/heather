# Which zlib 1.3.2 functions were checked?

Heather checked **84 of 1,910** build-specific cases, covering
**7 of 160** distinct file and function pairs. Each row starts with
a C definition in a library translation unit. Each column gives the
**shared / static** pair. Sizes refer to the unlinked object. A single value means the same
observation for both compilations.

- **body** means the checked instructions at this symbol meet the source contract.
- **jump** also assumes a resolved slot containing the address of the checked callee.
- For `zlibVersion` the proof checks the relocation and the linked instruction
  and string bytes observed in the shared library or statically linked caller.
- A number gives the ELF symbol size in bytes. Letters after equal sizes
  distinguish different bytes in that row. *yes* means a COFF symbol exists
  without a size field. Neither observation alone establishes correctness.
- An em dash means no text symbol had this name. *absent* means that build
  didn't have this C definition. Neither indicates a compiler error.
- The last column gives the first reason the importer stopped. A type in quotes
  needs support beyond the current unsigned fragment. More obstacles may follow.

The proof assumes correct preprocessing, the declared type environment, the
specified calling convention, loaded bytes and execution rights. Each proof
covers every input allowed by its call contract. Three functions share
a record reader and a separate layout probe. Only read mode requires
`past` for `gzeof`. For `gztell64` both modes require `past` and `pos`.
When `past` is zero, `skip` must be initialized and `pos + skip` must fit
a signed 64-bit integer. `gzbuffer` needs a readable size in both modes,
and write access to `want` only if the request succeeds.
There is no claim about the rest of zlib, the loader or general compiler correctness.

A separate [replacement experiment](c-zlib-migration.md) follows two
of these functions through one unchanged client. It checks the complete
files for sixteen links, including four in which an apparently installed
replacement never runs. The counts above are unchanged.

## Builds

CMake Release on x86-64. Each driver builds both the shared and static target.
Clang SI adds `-fsemantic-interposition`.

- GCC 14 used `gcc (Debian 14.2.0-19) 14.2.0` in `gnu17` mode.
- GCC 15 used `gcc-15 (Debian 15.3.0-8) 15.3.0` in `gnu23` mode.
- GCC 16 used `gcc-16 (Debian 16.2.0-9) 16.2.0` in `gnu23` mode.
- Clang used `Debian clang version 22.1.8 (1~deb13u5)` in `gnu17` mode.
- Clang SI used `Debian clang version 22.1.8 (1~deb13u5)` in `gnu17` mode.
- MinGW used `x86_64-w64-mingw32-gcc-posix (GCC) 14-posix` in `gnu17` mode.

Regenerate with `examples/c/zlib_audit.py`. The accompanying local
`inventory.json` records the commands, hashes, ranges and full diagnostics.

## How often does the compiler change the bytes?

Each row compares shared Linux builds on the definitions both contain.
The first three counts require a same-named symbol on both sides.
The other counts show where a symbol of that name exists. We compare
SHA-256 digests of raw ELF symbol ranges **before relocation**. Equal
bytes can still refer to different data or callees. Different bytes
can implement the same contract. The proof columns below are independent
of this comparison.

| Left | Right | Same bytes | Same size, different bytes | Different sizes | Left only | Right only | Neither |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GCC 14 | GCC 15 | 47 | 15 | 68 | 0 | 0 | 29 |
| GCC 14 | GCC 16 | 30 | 9 | 90 | 1 | 0 | 29 |
| GCC 14 | Clang | 11 | 5 | 110 | 4 | 5 | 24 |
| GCC 14 | Clang SI | 19 | 5 | 102 | 4 | 5 | 24 |
| GCC 15 | GCC 16 | 43 | 8 | 78 | 1 | 0 | 29 |
| GCC 15 | Clang | 11 | 3 | 112 | 4 | 5 | 24 |
| GCC 15 | Clang SI | 19 | 3 | 104 | 4 | 5 | 24 |
| GCC 16 | Clang | 11 | 3 | 111 | 4 | 6 | 24 |
| GCC 16 | Clang SI | 19 | 3 | 103 | 4 | 6 | 24 |
| Clang | Clang SI | 117 | 1 | 13 | 0 | 0 | 28 |

## By definition

| File | Definition | GCC 14 | GCC 15 | GCC 16 | Clang | Clang SI | MinGW | Proof or first obstacle |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| adler32.c | `adler32` | 7a / 7b | 7a / 7c | 7a / 7d | 7a | 7a | yes | CallExpr a call in an expression needs a model for the callee and its effects |
| adler32.c | `adler32_combine` | 221a | 230 | 230 | 221b | 221b | yes | parameter 'long' |
| adler32.c | `adler32_combine64` | 221a | 230 | 230 | 221b | 221b | yes | parameter 'long' (Linux). parameter 'long long' (MinGW) |
| adler32.c | `adler32_combine_` | — | — | — | — | — | — | parameter 'long' (Linux). parameter 'long long' (MinGW) |
| adler32.c | `adler32_z` | 1750 | 1738 | 1774 | 1067 | 1067 | yes | VarDecl expected an initialized automatic local |
| compress.c | `compress` | 11 / 46a | 11 / 46a | 11 / 46a | 46b | 11 / 46b | yes | result 'int' |
| compress.c | `compress2` | 40a | 40a | 40a | 40b | 40b | yes | result 'int' |
| compress.c | `compress2_z` | 333 | 332 | 431 | 324 | 324 | yes | result 'int' |
| compress.c | `compressBound` | **jump 5** / **body 47a** | **jump 5** / **body 47b** | **jump 5** / **body 47b** | **body 50** | **jump 5** / **body 50** | **body** | Proved under the call conditions |
| compress.c | `compressBound_z` | **body 47a** | **body 47b** | **body 47b** | **body 50** | **body 50** | **body** | Proved under the call conditions |
| compress.c | `compress_z` | 11a / 11b | 11a / 11b | 11a / 11c | 11a | 11a | yes | result 'int' |
| crc32.c | `byte_swap` | — | — | — | — | — | — | BinaryOperator unsupported operation or conversions for & |
| crc32.c | `crc32` | 7a / 7b | 7a / 7c | 7a / 7d | 7a | 7a | yes | CallExpr a call in an expression needs a model for the callee and its effects |
| crc32.c | `crc32_combine` | 5 / 241a | 5 / 241a | 5 / 305 | 241b | 5 / 241b | yes | parameter 'long' |
| crc32.c | `crc32_combine64` | 40 / 273a | 42 / 241a | 42 / 273b | 241b | 39 / 241b | yes | parameter 'long' (Linux). parameter 'long long' (MinGW) |
| crc32.c | `crc32_combine_gen` | 5 / 148 | 5 / 160 | 5 / 160 | 172 | 5 / 172 | yes | parameter 'long' |
| crc32.c | `crc32_combine_gen64` | 164 | 144 | 160 | 172 | 172 | yes | parameter 'long' (Linux). parameter 'long long' (MinGW) |
| crc32.c | `crc32_combine_op` | 78 / 94 | 95 / 79 | 95 / 79 | 81 | 81 | yes | CallExpr a call in an expression needs a model for the callee and its effects |
| crc32.c | `crc32_z` | 2804 | 2823 | 2911 | 2273 | 2273 | yes | DeclRefExpr array pointer outside a subscript |
| crc32.c | `crc_word` | — | — | — | — | — | — | VarDecl expected an initialized automatic local |
| crc32.c | `crc_word_big` | — | — | — | — | — | — | VarDecl expected an initialized automatic local |
| crc32.c | `get_crc_table` | 8 | 8 | 8 | 8 | 8 | yes | result 'const z_crc_t *(void)' |
| crc32.c | `multmodp` | — | — | — | — | — | — | VarDecl expected an initialized automatic local |
| crc32.c | `x2nmodp` | — | — | — | — | — | — | parameter 'long' (Linux). parameter 'long long' (MinGW) |
| deflate.c | `deflate` | 5966 / 6042 | 5958 / 5978 | 6188 / 113 | 3285 | 3285 | yes | result 'int' |
| deflate.c | `deflateBound` | 5 / 679 | 5 / 647 | 5 / 655 | 5 | 5 | yes | parameter 'z_stream *' |
| deflate.c | `deflateBound_z` | 679 | 647 | 655 | 490 | 490 | yes | parameter 'z_stream *' |
| deflate.c | `deflateCopy` | 735 | 751 | 728 | 606 | 606 | yes | result 'int' |
| deflate.c | `deflateEnd` | 324 | 308 | 296 | 283 | 283 | yes | result 'int' |
| deflate.c | `deflateGetDictionary` | 238 | 237 | 221 | 182 | 182 | yes | result 'int' |
| deflate.c | `deflateInit2_` | 821 / 1012a | 805 / 1012b | 867 / 1081 | 751 | 751 | yes | result 'int' |
| deflate.c | `deflateInit_` | 35 / 788a | 35 / 788b | 35 / 830 | 39 | 39 | yes | result 'int' |
| deflate.c | `deflateParams` | 1186 | 1183 | 1234 / 1314 | 481 | 481 | yes | result 'int' |
| deflate.c | `deflatePending` | 154 | 162 | 138 | 137 | 137 | yes | result 'int' |
| deflate.c | `deflatePrime` | 297 | 297 | 350 | 237 | 237 | yes | result 'int' |
| deflate.c | `deflateReset` | 235 / 509 | 244 / 525 | 247 / 497 | 215 | 215 | yes | result 'int' |
| deflate.c | `deflateResetKeep` | 285 | 333 | 306 | 243 | 243 | yes | result 'int' |
| deflate.c | `deflateSetDictionary` | 792a / 792b | 787 / 739 | 792c / 808 | 613 | 613 | yes | result 'int' |
| deflate.c | `deflateSetHeader` | 122 | 122 | 110 | 94 | 94 | yes | result 'int' |
| deflate.c | `deflateStateCheck` | — | — | — | — | — | — | result 'int' |
| deflate.c | `deflateTune` | 138a | 138b | 126 | 115 | 115 | yes | result 'int' |
| deflate.c | `deflateUsed` | 118 | 118 | 110 | 97 | 97 | yes | result 'int' |
| deflate.c | `deflate_fast` | 1467a / 1467b | 1455a / 1455b | 1468a / 1468b | 1378 | 1378 | yes | result 'block_state' |
| deflate.c | `deflate_huff` | — | — | — | 739 | 739 | — | result 'block_state' |
| deflate.c | `deflate_rle` | — | — | — | 1277 | 1277 | — | result 'block_state' |
| deflate.c | `deflate_slow` | 1883 / 1944 | 1946 / 1991 | 1938 / 1982 | 1805 | 1805 | yes | result 'block_state' |
| deflate.c | `deflate_stored` | 2407 | 2411 | 2344 | 1518 | 1518 | yes | result 'block_state' |
| deflate.c | `fill_window` | 1494 | 1444 | 1374 | 1092 | 1092 | yes | result 'void' |
| deflate.c | `flush_pending` | — | — | — | 92 | 92 | — | result 'void' |
| deflate.c | `lm_init` | — | — | — | — | — | — | result 'void' |
| deflate.c | `longest_match` | 525 | 522a | 522b | 701 | 701 | yes | parameter 'deflate_state *' |
| deflate.c | `putShortMSB` | — | — | — | — | — | — | result 'void' |
| deflate.c | `read_buf` | — | — | — | — | — | — | parameter 'z_stream *' |
| deflate.c | `slide_hash` | — | — | — | 435 | 435 | — | result 'void' |
| gzclose.c | `gzclose` | 35 | 35 | 35 | 29 | 29 | yes | result 'int' |
| gzlib.c | `gz_error` | 251 | 275 | 320 | 246 | 246 | yes | result 'void' |
| gzlib.c | `gz_intmax` | **body 6** | **body 6** | **body 6** | **body 6** | **body 6** | **body** | Proved under the call conditions |
| gzlib.c | `gz_open` | 984 / 1044 | 986 / 1025 | 1156 / 1159 | 876 | 876 | yes | result 'gzFile' |
| gzlib.c | `gz_reset` | — | — | — | — | — | — | result 'void' |
| gzlib.c | `gzbuffer` | **body 62** | **body 62** | **body 62** | **body 56** | **body 56** | **body** | Proved the status and the four-byte write on success. Failure leaves memory unchanged |
| gzlib.c | `gzclearerr` | 65 / 113 | 65 / 138 | 65 / 138 | 83 | 83 | yes | result 'void' |
| gzlib.c | `gzdopen` | 106a / 106b | 106c / 106d | 148a / 148b | 95 | 95 | yes | result 'gzFile' |
| gzlib.c | `gzeof` | **body 28a** | **body 28a** | **body 28b** | **body 20** | **body 20** | **body** | Proved for a null or valid state handle |
| gzlib.c | `gzerror` | 83a | 83b | 83b | 70 | 70 | yes | result 'const char *(gzFile, int *)' |
| gzlib.c | `gzoffset` | 5 / 94 | 5 / 97 | 5 / 88 | 95 | 5 / 95 | yes | result 'off_t' |
| gzlib.c | `gzoffset64` | 94 | 97 | 88 | 95 | 95 | yes | result 'off64_t' (Linux). result 'long long' (MinGW) |
| gzlib.c | `gzopen` | 13a / 13b | 13a / 13c | 13d / 13e | 10 | 10 | yes | result 'gzFile' |
| gzlib.c | `gzopen64` | 13a / 13b | 13a / 13c | 13d / 13e | 13f | 13f | yes | result 'gzFile' |
| gzlib.c | `gzopen_w` | absent | absent | absent | absent | absent | yes | result 'gzFile' |
| gzlib.c | `gzrewind` | 171 / 211 | 183 / 215 | 175 / 223 | 202 | 202 | yes | result 'int' |
| gzlib.c | `gzseek` | 5 / 412 | 5 / 520 | 5 / 480 | 5 | 5 | yes | result 'off_t' |
| gzlib.c | `gzseek64` | 383 / 412 | 474 / 520 | 434 / 480 | 400 | 400 | yes | result 'off64_t' (Linux). result 'long long' (MinGW) |
| gzlib.c | `gztell` | 5 / 56a | 5 / 56a | 5 / 56b | 53 | 5 / 53 | yes | result 'off_t' |
| gzlib.c | `gztell64` | **body 56a** | **body 56a** | **body 56b** | **body 53** | **body 53** | **body** | Proved for a null or valid handle and a defined signed sum when evaluated |
| gzread.c | `gz_avail` | 565 | 566 | — | 628 | 628 | yes | result 'int' |
| gzread.c | `gz_decomp` | 503 | 508 | 765 | 359 | 359 | yes | result 'int' |
| gzread.c | `gz_fetch` | 190a | 190a | 190b | 329 | 329 | yes | result 'int' |
| gzread.c | `gz_load` | 175a | 175b | 196 | — | — | yes | result 'int' |
| gzread.c | `gz_look` | 513 | 520 | 1118 | 464 | 464 | yes | result 'int' |
| gzread.c | `gz_read` | 564 | 584 | 640 | 571a | 571b / 571a | yes | parameter 'gz_state *' |
| gzread.c | `gz_skip` | 288 | 288 | 307 | — | — | yes | result 'int' |
| gzread.c | `gzclose_r` | 151a | 151b | 183 | 138 | 138 | yes | result 'int' |
| gzread.c | `gzdirect` | 83a / 83b | 83c / 83d | 83e / 83f | 61 | 61 | yes | result 'int' |
| gzread.c | `gzfread` | 163 | 170 | 184 | 165 | 165 | yes | parameter 'void *' |
| gzread.c | `gzgetc` | 147 | 149 | 152 | 127 | 127 | yes | result 'int' |
| gzread.c | `gzgetc_` | 5 / 147 | 5 / 149 | 5 / 152 | 127 | 5 / 127 | yes | result 'int' |
| gzread.c | `gzgets` | 372a / 372b | 386a / 386b | 457a / 457b | 418 | 418 | yes | result 'char *(gzFile, char *, int)' |
| gzread.c | `gzread` | 177 | 167a | 167b | 172 | 172 | yes | result 'int' |
| gzread.c | `gzungetc` | 632 / 648 | 634 / 650 | 714 / 698 | 391 | 391 | yes | result 'int' |
| gzwrite.c | `gz_comp` | 640a | 640b | 771 | 566 | 566 | yes | result 'int' |
| gzwrite.c | `gz_init` | 260 | 263 | 292 | 256 | 256 | yes | result 'int' |
| gzwrite.c | `gz_vacate` | — | — | — | 76 | 76 | — | result 'int' |
| gzwrite.c | `gz_write` | 491 | 496 | 652 | 359 | 359 | yes | parameter 'gz_state *' |
| gzwrite.c | `gz_zero` | 160 | 168 | 176 | 234 | 234 | yes | result 'int' |
| gzwrite.c | `gzclose_w` | 199a / 199b | 199c / 199d | 215a / 215b | 180 | 180 | yes | result 'int' |
| gzwrite.c | `gzflush` | 125a / 125b | 118a / 118b | 119a / 119b | 106 | 106 | yes | result 'int' |
| gzwrite.c | `gzfwrite` | 153 | 170 | 184 | 162 | 162 | yes | parameter 'void' |
| gzwrite.c | `gzprintf` | 143 / 762 | 143 / 770 | 143 / 994 | 139 | 139 | yes | FunctionDecl variadic function |
| gzwrite.c | `gzputc` | 235 | 246 | 239 | 226 | 226 | yes | result 'int' |
| gzwrite.c | `gzputs` | 135 | 134 | 139 | 160 | 160 | yes | result 'int' |
| gzwrite.c | `gzsetparams` | 240a / 240b | 240c / 240d | 321a / 321b | 189 | 189 | yes | result 'int' |
| gzwrite.c | `gzvprintf` | 618 | 640 | 748 | 428 | 428 | yes | result 'int' |
| gzwrite.c | `gzwrite` | 118 | 117 | 121 | 95 | 95 | yes | result 'int' |
| infback.c | `inflateBack` | 5952 | 5988 | 5895 | 4908 | 4908 | yes | result 'int' |
| infback.c | `inflateBackEnd` | 58 | 54 | 54 | 53 | 53 | yes | result 'int' |
| infback.c | `inflateBackInit_` | 254 | 253 | 253 | 228 | 228 | yes | result 'int' |
| inffast.c | `inflate_fast` | 5344 | 5275 | 4864 | 2918 | 2918 | yes | result 'void' |
| inflate.c | `inflate` | 9626 / 9658 | 10126 / 10142 | 10019 / 10051 | 10099 | 10099 | yes | result 'int' |
| inflate.c | `inflateCodesUsed` | 104 | 104 | 86 | 75 | 75 | yes | parameter 'z_stream *' |
| inflate.c | `inflateCopy` | 803 | 806 | 742 | 437 | 437 | yes | result 'int' |
| inflate.c | `inflateEnd` | 134 | 120 | 112 | 114 | 114 | yes | result 'int' |
| inflate.c | `inflateGetDictionary` | 172 | 201 | 178 | 157 | 157 | yes | result 'int' |
| inflate.c | `inflateGetHeader` | 104 | 104 | 76 | 72 | 72 | yes | result 'int' |
| inflate.c | `inflateInit2_` | 296a / 285a | 296b / 285b | 347 / 311 | 225 | 225 | yes | result 'int' |
| inflate.c | `inflateInit_` | 15 / 301 | 15 / 406 | 15 / 380 | 250 | 15 / 250 | yes | result 'int' |
| inflate.c | `inflateMark` | 135 | 135 | 119 | 108 | 108 | yes | result 'long' |
| inflate.c | `inflatePrime` | 153 | 169 | 163 | 129 | 129 | yes | result 'int' |
| inflate.c | `inflateReset` | 82 / 248a | 82 / 248b | 82 / 220 | 206 | 72 / 206 | yes | result 'int' |
| inflate.c | `inflateReset2` | 214 / 455 | 231 / 435 | 231 / 436 | 434 | 206 / 434 | yes | result 'int' |
| inflate.c | `inflateResetKeep` | 232a | 232b | 205 | 191 | 191 | yes | result 'int' |
| inflate.c | `inflateSetDictionary` | 258a / 258b | 267a / 267b | 257a / 257b | 452 | 452 | yes | result 'int' |
| inflate.c | `inflateStateCheck` | — | — | — | — | — | — | result 'int' |
| inflate.c | `inflateSync` | 817 / 802 | 832 / 818 | 792 / 794 | 649 | 537 / 649 | yes | result 'int' |
| inflate.c | `inflateSyncPoint` | 86 | 86 | 83 | 73 | 73 | yes | result 'int' |
| inflate.c | `inflateUndermine` | 86 | 86 | 72 | 68 | 68 | yes | result 'int' |
| inflate.c | `inflateValidate` | 120 | 120 | 89a | 89b | 89b | yes | result 'int' |
| inflate.c | `syncsearch` | — | — | — | — | — | — | parameter 'unsigned int *' |
| inflate.c | `updatewindow` | 298a | 298b | 289 | — | — | yes | result 'int' |
| inftrees.c | `inflate_fixed` | 40 | 40 | 43 | 37 | 37 | yes | result 'void' |
| inftrees.c | `inflate_table` | 3684 | 3660 | 3530 | 2058 | 2058 | yes | result 'int' |
| trees.c | `_tr_align` | 322 | 305 | 305 | 354 | 354 | yes | result 'void' |
| trees.c | `_tr_flush_bits` | 136 | 136 | 136 | 137 | 137 | yes | result 'void' |
| trees.c | `_tr_flush_block` | 2247 | 2122 | 2104 | 2965 | 2965 | yes | result 'void' |
| trees.c | `_tr_init` | 327 | 321 | 321 | 618 | 618 | yes | result 'void' |
| trees.c | `_tr_stored_block` | 406 | 423 | 423 | 404 | 404 | yes | result 'void' |
| trees.c | `_tr_tally` | 203a / 203b | 221a / 221b | 221a / 221b | 189 | 189 | yes | result 'int' |
| trees.c | `bi_flush` | — | — | — | — | — | — | result 'void' |
| trees.c | `bi_reverse` | — | — | — | — | — | — | parameter 'int' |
| trees.c | `bi_windup` | — | — | — | — | — | — | result 'void' |
| trees.c | `build_bl_tree` | — | — | — | — | — | — | result 'int' |
| trees.c | `build_tree` | 3070 | 2935 | 2953 | 2168 | 2168 | yes | result 'void' |
| trees.c | `compress_block` | 1085a / 1085b | 1069a / 1069b | 1133a / 1133b | 1124 | 1124 | yes | result 'void' |
| trees.c | `detect_data_type` | — | — | — | — | — | — | result 'int' |
| trees.c | `gen_bitlen` | — | — | — | — | — | — | result 'void' |
| trees.c | `gen_codes` | — | — | — | — | — | — | result 'void' |
| trees.c | `init_block` | — | — | — | — | — | — | result 'void' |
| trees.c | `pqdownheap` | — | — | — | — | — | — | result 'void' |
| trees.c | `scan_tree` | 550a | 550b | 518 | — | — | yes | result 'void' |
| trees.c | `send_all_trees` | — | — | — | — | — | — | result 'void' |
| trees.c | `send_tree` | 2095 | 2110 | 2325 | 1369 | 1369 | yes | result 'void' |
| trees.c | `tr_static_init` | — | — | — | — | — | — | result 'void' |
| uncompr.c | `uncompress` | 24 / 46a | 24 / 46a | 24 / 46a | 46b | 15 / 46b | yes | result 'int' |
| uncompr.c | `uncompress2` | 63 | 63 | 63 | 68 | 68 | yes | result 'int' |
| uncompr.c | `uncompress2_z` | 361a | 361b | 488 | 369 | 369 | yes | result 'int' |
| uncompr.c | `uncompress_z` | 24 | 24 | 24 | 15 | 15 | yes | result 'int' |
| zutil.c | `zError` | 36a / 36b | 36a / 36b | 34a / 34b | 36c / 36d | 36c / 36d | yes | result 'const char *(int)' |
| zutil.c | `zcalloc` | 10 | 10 | 10 | 10 | 10 | yes | result 'voidpf' |
| zutil.c | `zcfree` | 8 | 8 | 8 | 8 | 8 | yes | result 'void' |
| zutil.c | `zlibCompileFlags` | 6 | 6 | 6 | 6 | 6 | yes | VarDecl expected an initialized automatic local |
| zutil.c | `zlibVersion` | **body 8** | **body 8** | **body 8** | **body 8** | **body 8** | **body** | Proved the returned pointer and terminated string after relocation |
