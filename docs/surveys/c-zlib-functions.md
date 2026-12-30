# Which zlib 1.3.2 functions were checked?

Heather checked **32 of 1274** build-specific cases, covering
**4 of 160** distinct file and function pairs. Each row starts with
a C definition in a library translation unit. Columns refer to the objects
used for each target, before archiving or linking.

- **body** means the checked instructions at this symbol meet the source contract.
- **jump** also assumes a resolved slot containing the address of the checked callee.
- A number gives the ELF symbol size in bytes. *yes* means a COFF symbol exists
  without a size field. Neither observation alone establishes correctness.
- An em dash means no text symbol had this name. *absent* means that build
  didn't have this C definition. Neither indicates a compiler error.
- The last column gives the first reason the importer stopped. A type in quotes
  needs support beyond the current unsigned fragment. More obstacles may follow.

The proof assumes correct preprocessing, the declared type environment, the
specified calling convention, loaded bytes and execution rights. Each proof
covers every input allowed by its call contract. `gzeof` uses the record
reader and a separate layout probe. Only read mode requires a value of `past`.
It makes no claim about the rest of zlib, the loader or general compiler correctness.

## Builds

CMake Release on x86-64. Each driver builds both the shared and static target.
Clang SI adds `-fsemantic-interposition`.

- GCC used `gcc (Debian 14.2.0-19) 14.2.0` in `gnu17` mode.
- Clang used `Debian clang version 22.1.8 (1~deb13u5)` in `gnu17` mode.
- Clang SI used `Debian clang version 22.1.8 (1~deb13u5)` in `gnu17` mode.
- MinGW used `x86_64-w64-mingw32-gcc-posix (GCC) 14-posix` in `gnu17` mode.

Regenerate with `examples/c/zlib_audit.py`. The accompanying local
`inventory.json` records the commands, hashes, ranges and full diagnostics.

## By definition

| File | Definition | GCC shared | GCC static | Clang shared | Clang static | Clang SI shared | Clang SI static | MinGW shared | MinGW static | Proof or first obstacle |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| adler32.c | `adler32` | 7 | 7 | 7 | 7 | 7 | 7 | yes | yes | CallExpr a call in an expression needs a model for the callee and its effects |
| adler32.c | `adler32_combine` | 221 | 221 | 221 | 221 | 221 | 221 | yes | yes | parameter 'long' |
| adler32.c | `adler32_combine64` | 221 | 221 | 221 | 221 | 221 | 221 | yes | yes | parameter 'long' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). parameter 'long long' (MinGW shared, MinGW static) |
| adler32.c | `adler32_combine_` | — | — | — | — | — | — | — | — | parameter 'long' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). parameter 'long long' (MinGW shared, MinGW static) |
| adler32.c | `adler32_z` | 1750 | 1750 | 1067 | 1067 | 1067 | 1067 | yes | yes | VarDecl expected an initialized automatic local |
| compress.c | `compress` | 11 | 46 | 46 | 46 | 11 | 46 | yes | yes | result 'int' |
| compress.c | `compress2` | 40 | 40 | 40 | 40 | 40 | 40 | yes | yes | result 'int' |
| compress.c | `compress2_z` | 333 | 333 | 324 | 324 | 324 | 324 | yes | yes | result 'int' |
| compress.c | `compressBound` | **jump 5** | **body 47** | **body 50** | **body 50** | **jump 5** | **body 50** | **body** | **body** | Proved under the call conditions |
| compress.c | `compressBound_z` | **body 47** | **body 47** | **body 50** | **body 50** | **body 50** | **body 50** | **body** | **body** | Proved under the call conditions |
| compress.c | `compress_z` | 11 | 11 | 11 | 11 | 11 | 11 | yes | yes | result 'int' |
| crc32.c | `byte_swap` | — | — | — | — | — | — | — | — | BinaryOperator unsupported operation or conversions for & |
| crc32.c | `crc32` | 7 | 7 | 7 | 7 | 7 | 7 | yes | yes | CallExpr a call in an expression needs a model for the callee and its effects |
| crc32.c | `crc32_combine` | 5 | 241 | 241 | 241 | 5 | 241 | yes | yes | parameter 'long' |
| crc32.c | `crc32_combine64` | 40 | 273 | 241 | 241 | 39 | 241 | yes | yes | parameter 'long' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). parameter 'long long' (MinGW shared, MinGW static) |
| crc32.c | `crc32_combine_gen` | 5 | 148 | 172 | 172 | 5 | 172 | yes | yes | parameter 'long' |
| crc32.c | `crc32_combine_gen64` | 164 | 164 | 172 | 172 | 172 | 172 | yes | yes | parameter 'long' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). parameter 'long long' (MinGW shared, MinGW static) |
| crc32.c | `crc32_combine_op` | 78 | 94 | 81 | 81 | 81 | 81 | yes | yes | CallExpr a call in an expression needs a model for the callee and its effects |
| crc32.c | `crc32_z` | 2804 | 2804 | 2273 | 2273 | 2273 | 2273 | yes | yes | DeclRefExpr array pointer outside a subscript |
| crc32.c | `crc_word` | — | — | — | — | — | — | — | — | VarDecl expected an initialized automatic local |
| crc32.c | `crc_word_big` | — | — | — | — | — | — | — | — | VarDecl expected an initialized automatic local |
| crc32.c | `get_crc_table` | 8 | 8 | 8 | 8 | 8 | 8 | yes | yes | result 'const z_crc_t *(void)' |
| crc32.c | `multmodp` | — | — | — | — | — | — | — | — | VarDecl expected an initialized automatic local |
| crc32.c | `x2nmodp` | — | — | — | — | — | — | — | — | parameter 'long' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). parameter 'long long' (MinGW shared, MinGW static) |
| deflate.c | `deflate` | 5966 | 6042 | 3285 | 3285 | 3285 | 3285 | yes | yes | result 'int' |
| deflate.c | `deflateBound` | 5 | 679 | 5 | 5 | 5 | 5 | yes | yes | parameter 'z_stream *' |
| deflate.c | `deflateBound_z` | 679 | 679 | 490 | 490 | 490 | 490 | yes | yes | parameter 'z_stream *' |
| deflate.c | `deflateCopy` | 735 | 735 | 606 | 606 | 606 | 606 | yes | yes | result 'int' |
| deflate.c | `deflateEnd` | 324 | 324 | 283 | 283 | 283 | 283 | yes | yes | result 'int' |
| deflate.c | `deflateGetDictionary` | 238 | 238 | 182 | 182 | 182 | 182 | yes | yes | result 'int' |
| deflate.c | `deflateInit2_` | 821 | 1012 | 751 | 751 | 751 | 751 | yes | yes | result 'int' |
| deflate.c | `deflateInit_` | 35 | 788 | 39 | 39 | 39 | 39 | yes | yes | result 'int' |
| deflate.c | `deflateParams` | 1186 | 1186 | 481 | 481 | 481 | 481 | yes | yes | result 'int' |
| deflate.c | `deflatePending` | 154 | 154 | 137 | 137 | 137 | 137 | yes | yes | result 'int' |
| deflate.c | `deflatePrime` | 297 | 297 | 237 | 237 | 237 | 237 | yes | yes | result 'int' |
| deflate.c | `deflateReset` | 235 | 509 | 215 | 215 | 215 | 215 | yes | yes | result 'int' |
| deflate.c | `deflateResetKeep` | 285 | 285 | 243 | 243 | 243 | 243 | yes | yes | result 'int' |
| deflate.c | `deflateSetDictionary` | 792 | 792 | 613 | 613 | 613 | 613 | yes | yes | result 'int' |
| deflate.c | `deflateSetHeader` | 122 | 122 | 94 | 94 | 94 | 94 | yes | yes | result 'int' |
| deflate.c | `deflateStateCheck` | — | — | — | — | — | — | — | — | result 'int' |
| deflate.c | `deflateTune` | 138 | 138 | 115 | 115 | 115 | 115 | yes | yes | result 'int' |
| deflate.c | `deflateUsed` | 118 | 118 | 97 | 97 | 97 | 97 | yes | yes | result 'int' |
| deflate.c | `deflate_fast` | 1467 | 1467 | 1378 | 1378 | 1378 | 1378 | yes | yes | result 'block_state' |
| deflate.c | `deflate_huff` | — | — | 739 | 739 | 739 | 739 | — | — | result 'block_state' |
| deflate.c | `deflate_rle` | — | — | 1277 | 1277 | 1277 | 1277 | — | — | result 'block_state' |
| deflate.c | `deflate_slow` | 1883 | 1944 | 1805 | 1805 | 1805 | 1805 | yes | yes | result 'block_state' |
| deflate.c | `deflate_stored` | 2407 | 2407 | 1518 | 1518 | 1518 | 1518 | yes | yes | result 'block_state' |
| deflate.c | `fill_window` | 1494 | 1494 | 1092 | 1092 | 1092 | 1092 | yes | yes | result 'void' |
| deflate.c | `flush_pending` | — | — | 92 | 92 | 92 | 92 | — | — | result 'void' |
| deflate.c | `lm_init` | — | — | — | — | — | — | — | — | result 'void' |
| deflate.c | `longest_match` | 525 | 525 | 701 | 701 | 701 | 701 | yes | yes | parameter 'deflate_state *' |
| deflate.c | `putShortMSB` | — | — | — | — | — | — | — | — | result 'void' |
| deflate.c | `read_buf` | — | — | — | — | — | — | — | — | parameter 'z_stream *' |
| deflate.c | `slide_hash` | — | — | 435 | 435 | 435 | 435 | — | — | result 'void' |
| gzclose.c | `gzclose` | 35 | 35 | 29 | 29 | 29 | 29 | yes | yes | result 'int' |
| gzlib.c | `gz_error` | 251 | 251 | 246 | 246 | 246 | 246 | yes | yes | result 'void' |
| gzlib.c | `gz_intmax` | **body 6** | **body 6** | **body 6** | **body 6** | **body 6** | **body 6** | **body** | **body** | Proved under the call conditions |
| gzlib.c | `gz_open` | 984 | 1044 | 876 | 876 | 876 | 876 | yes | yes | result 'gzFile' |
| gzlib.c | `gz_reset` | — | — | — | — | — | — | — | — | result 'void' |
| gzlib.c | `gzbuffer` | 62 | 62 | 56 | 56 | 56 | 56 | yes | yes | result 'int' |
| gzlib.c | `gzclearerr` | 65 | 113 | 83 | 83 | 83 | 83 | yes | yes | result 'void' |
| gzlib.c | `gzdopen` | 106 | 106 | 95 | 95 | 95 | 95 | yes | yes | result 'gzFile' |
| gzlib.c | `gzeof` | **body 28** | **body 28** | **body 20** | **body 20** | **body 20** | **body 20** | **body** | **body** | Proved for a null or valid state handle |
| gzlib.c | `gzerror` | 83 | 83 | 70 | 70 | 70 | 70 | yes | yes | result 'const char *(gzFile, int *)' |
| gzlib.c | `gzoffset` | 5 | 94 | 95 | 95 | 5 | 95 | yes | yes | result 'off_t' |
| gzlib.c | `gzoffset64` | 94 | 94 | 95 | 95 | 95 | 95 | yes | yes | result 'off64_t' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). result 'long long' (MinGW shared, MinGW static) |
| gzlib.c | `gzopen` | 13 | 13 | 10 | 10 | 10 | 10 | yes | yes | result 'gzFile' |
| gzlib.c | `gzopen64` | 13 | 13 | 13 | 13 | 13 | 13 | yes | yes | result 'gzFile' |
| gzlib.c | `gzopen_w` | absent | absent | absent | absent | absent | absent | yes | yes | result 'gzFile' |
| gzlib.c | `gzrewind` | 171 | 211 | 202 | 202 | 202 | 202 | yes | yes | result 'int' |
| gzlib.c | `gzseek` | 5 | 412 | 5 | 5 | 5 | 5 | yes | yes | result 'off_t' |
| gzlib.c | `gzseek64` | 383 | 412 | 400 | 400 | 400 | 400 | yes | yes | result 'off64_t' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). result 'long long' (MinGW shared, MinGW static) |
| gzlib.c | `gztell` | 5 | 56 | 53 | 53 | 5 | 53 | yes | yes | result 'off_t' |
| gzlib.c | `gztell64` | 56 | 56 | 53 | 53 | 53 | 53 | yes | yes | result 'off64_t' (GCC shared, GCC static, Clang shared, Clang static, Clang SI shared, Clang SI static). result 'long long' (MinGW shared, MinGW static) |
| gzread.c | `gz_avail` | 565 | 565 | 628 | 628 | 628 | 628 | yes | yes | result 'int' |
| gzread.c | `gz_decomp` | 503 | 503 | 359 | 359 | 359 | 359 | yes | yes | result 'int' |
| gzread.c | `gz_fetch` | 190 | 190 | 329 | 329 | 329 | 329 | yes | yes | result 'int' |
| gzread.c | `gz_load` | 175 | 175 | — | — | — | — | yes | yes | result 'int' |
| gzread.c | `gz_look` | 513 | 513 | 464 | 464 | 464 | 464 | yes | yes | result 'int' |
| gzread.c | `gz_read` | 564 | 564 | 571 | 571 | 571 | 571 | yes | yes | parameter 'gz_state *' |
| gzread.c | `gz_skip` | 288 | 288 | — | — | — | — | yes | yes | result 'int' |
| gzread.c | `gzclose_r` | 151 | 151 | 138 | 138 | 138 | 138 | yes | yes | result 'int' |
| gzread.c | `gzdirect` | 83 | 83 | 61 | 61 | 61 | 61 | yes | yes | result 'int' |
| gzread.c | `gzfread` | 163 | 163 | 165 | 165 | 165 | 165 | yes | yes | parameter 'void *' |
| gzread.c | `gzgetc` | 147 | 147 | 127 | 127 | 127 | 127 | yes | yes | result 'int' |
| gzread.c | `gzgetc_` | 5 | 147 | 127 | 127 | 5 | 127 | yes | yes | result 'int' |
| gzread.c | `gzgets` | 372 | 372 | 418 | 418 | 418 | 418 | yes | yes | result 'char *(gzFile, char *, int)' |
| gzread.c | `gzread` | 177 | 177 | 172 | 172 | 172 | 172 | yes | yes | result 'int' |
| gzread.c | `gzungetc` | 632 | 648 | 391 | 391 | 391 | 391 | yes | yes | result 'int' |
| gzwrite.c | `gz_comp` | 640 | 640 | 566 | 566 | 566 | 566 | yes | yes | result 'int' |
| gzwrite.c | `gz_init` | 260 | 260 | 256 | 256 | 256 | 256 | yes | yes | result 'int' |
| gzwrite.c | `gz_vacate` | — | — | 76 | 76 | 76 | 76 | — | — | result 'int' |
| gzwrite.c | `gz_write` | 491 | 491 | 359 | 359 | 359 | 359 | yes | yes | parameter 'gz_state *' |
| gzwrite.c | `gz_zero` | 160 | 160 | 234 | 234 | 234 | 234 | yes | yes | result 'int' |
| gzwrite.c | `gzclose_w` | 199 | 199 | 180 | 180 | 180 | 180 | yes | yes | result 'int' |
| gzwrite.c | `gzflush` | 125 | 125 | 106 | 106 | 106 | 106 | yes | yes | result 'int' |
| gzwrite.c | `gzfwrite` | 153 | 153 | 162 | 162 | 162 | 162 | yes | yes | parameter 'void' |
| gzwrite.c | `gzprintf` | 143 | 762 | 139 | 139 | 139 | 139 | yes | yes | FunctionDecl variadic function |
| gzwrite.c | `gzputc` | 235 | 235 | 226 | 226 | 226 | 226 | yes | yes | result 'int' |
| gzwrite.c | `gzputs` | 135 | 135 | 160 | 160 | 160 | 160 | yes | yes | result 'int' |
| gzwrite.c | `gzsetparams` | 240 | 240 | 189 | 189 | 189 | 189 | yes | yes | result 'int' |
| gzwrite.c | `gzvprintf` | 618 | 618 | 428 | 428 | 428 | 428 | yes | yes | result 'int' |
| gzwrite.c | `gzwrite` | 118 | 118 | 95 | 95 | 95 | 95 | yes | yes | result 'int' |
| infback.c | `inflateBack` | 5952 | 5952 | 4908 | 4908 | 4908 | 4908 | yes | yes | result 'int' |
| infback.c | `inflateBackEnd` | 58 | 58 | 53 | 53 | 53 | 53 | yes | yes | result 'int' |
| infback.c | `inflateBackInit_` | 254 | 254 | 228 | 228 | 228 | 228 | yes | yes | result 'int' |
| inffast.c | `inflate_fast` | 5344 | 5344 | 2918 | 2918 | 2918 | 2918 | yes | yes | result 'void' |
| inflate.c | `inflate` | 9626 | 9658 | 10099 | 10099 | 10099 | 10099 | yes | yes | result 'int' |
| inflate.c | `inflateCodesUsed` | 104 | 104 | 75 | 75 | 75 | 75 | yes | yes | parameter 'z_stream *' |
| inflate.c | `inflateCopy` | 803 | 803 | 437 | 437 | 437 | 437 | yes | yes | result 'int' |
| inflate.c | `inflateEnd` | 134 | 134 | 114 | 114 | 114 | 114 | yes | yes | result 'int' |
| inflate.c | `inflateGetDictionary` | 172 | 172 | 157 | 157 | 157 | 157 | yes | yes | result 'int' |
| inflate.c | `inflateGetHeader` | 104 | 104 | 72 | 72 | 72 | 72 | yes | yes | result 'int' |
| inflate.c | `inflateInit2_` | 296 | 285 | 225 | 225 | 225 | 225 | yes | yes | result 'int' |
| inflate.c | `inflateInit_` | 15 | 301 | 250 | 250 | 15 | 250 | yes | yes | result 'int' |
| inflate.c | `inflateMark` | 135 | 135 | 108 | 108 | 108 | 108 | yes | yes | result 'long' |
| inflate.c | `inflatePrime` | 153 | 153 | 129 | 129 | 129 | 129 | yes | yes | result 'int' |
| inflate.c | `inflateReset` | 82 | 248 | 206 | 206 | 72 | 206 | yes | yes | result 'int' |
| inflate.c | `inflateReset2` | 214 | 455 | 434 | 434 | 206 | 434 | yes | yes | result 'int' |
| inflate.c | `inflateResetKeep` | 232 | 232 | 191 | 191 | 191 | 191 | yes | yes | result 'int' |
| inflate.c | `inflateSetDictionary` | 258 | 258 | 452 | 452 | 452 | 452 | yes | yes | result 'int' |
| inflate.c | `inflateStateCheck` | — | — | — | — | — | — | — | — | result 'int' |
| inflate.c | `inflateSync` | 817 | 802 | 649 | 649 | 537 | 649 | yes | yes | result 'int' |
| inflate.c | `inflateSyncPoint` | 86 | 86 | 73 | 73 | 73 | 73 | yes | yes | result 'int' |
| inflate.c | `inflateUndermine` | 86 | 86 | 68 | 68 | 68 | 68 | yes | yes | result 'int' |
| inflate.c | `inflateValidate` | 120 | 120 | 89 | 89 | 89 | 89 | yes | yes | result 'int' |
| inflate.c | `syncsearch` | — | — | — | — | — | — | — | — | parameter 'unsigned int *' |
| inflate.c | `updatewindow` | 298 | 298 | — | — | — | — | yes | yes | result 'int' |
| inftrees.c | `inflate_fixed` | 40 | 40 | 37 | 37 | 37 | 37 | yes | yes | result 'void' |
| inftrees.c | `inflate_table` | 3684 | 3684 | 2058 | 2058 | 2058 | 2058 | yes | yes | result 'int' |
| trees.c | `_tr_align` | 322 | 322 | 354 | 354 | 354 | 354 | yes | yes | result 'void' |
| trees.c | `_tr_flush_bits` | 136 | 136 | 137 | 137 | 137 | 137 | yes | yes | result 'void' |
| trees.c | `_tr_flush_block` | 2247 | 2247 | 2965 | 2965 | 2965 | 2965 | yes | yes | result 'void' |
| trees.c | `_tr_init` | 327 | 327 | 618 | 618 | 618 | 618 | yes | yes | result 'void' |
| trees.c | `_tr_stored_block` | 406 | 406 | 404 | 404 | 404 | 404 | yes | yes | result 'void' |
| trees.c | `_tr_tally` | 203 | 203 | 189 | 189 | 189 | 189 | yes | yes | result 'int' |
| trees.c | `bi_flush` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `bi_reverse` | — | — | — | — | — | — | — | — | parameter 'int' |
| trees.c | `bi_windup` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `build_bl_tree` | — | — | — | — | — | — | — | — | result 'int' |
| trees.c | `build_tree` | 3070 | 3070 | 2168 | 2168 | 2168 | 2168 | yes | yes | result 'void' |
| trees.c | `compress_block` | 1085 | 1085 | 1124 | 1124 | 1124 | 1124 | yes | yes | result 'void' |
| trees.c | `detect_data_type` | — | — | — | — | — | — | — | — | result 'int' |
| trees.c | `gen_bitlen` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `gen_codes` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `init_block` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `pqdownheap` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `scan_tree` | 550 | 550 | — | — | — | — | yes | yes | result 'void' |
| trees.c | `send_all_trees` | — | — | — | — | — | — | — | — | result 'void' |
| trees.c | `send_tree` | 2095 | 2095 | 1369 | 1369 | 1369 | 1369 | yes | yes | result 'void' |
| trees.c | `tr_static_init` | — | — | — | — | — | — | — | — | result 'void' |
| uncompr.c | `uncompress` | 24 | 46 | 46 | 46 | 15 | 46 | yes | yes | result 'int' |
| uncompr.c | `uncompress2` | 63 | 63 | 68 | 68 | 68 | 68 | yes | yes | result 'int' |
| uncompr.c | `uncompress2_z` | 361 | 361 | 369 | 369 | 369 | 369 | yes | yes | result 'int' |
| uncompr.c | `uncompress_z` | 24 | 24 | 15 | 15 | 15 | 15 | yes | yes | result 'int' |
| zutil.c | `zError` | 36 | 36 | 36 | 36 | 36 | 36 | yes | yes | result 'const char *(int)' |
| zutil.c | `zcalloc` | 10 | 10 | 10 | 10 | 10 | 10 | yes | yes | result 'voidpf' |
| zutil.c | `zcfree` | 8 | 8 | 8 | 8 | 8 | 8 | yes | yes | result 'void' |
| zutil.c | `zlibCompileFlags` | 6 | 6 | 6 | 6 | 6 | 6 | yes | yes | VarDecl expected an initialized automatic local |
| zutil.c | `zlibVersion` | 8 | 8 | 8 | 8 | 8 | 8 | yes | yes | result 'const char *(void)' |
