/* Append only for syntax checks on the saved preprocessed input. */
_Static_assert(sizeof(void *) == 8 && sizeof(int) == 4, "data model");
_Static_assert((unsigned char)-1 == 255 && (unsigned)-1 == 4294967295U, "no padding");
_Static_assert(~0 == -1 && (unsigned)-1 == 0xffffffffU, "signed int");
_Static_assert(__builtin_types_compatible_p(u8, unsigned char), "u8");
_Static_assert(__builtin_types_compatible_p(u32, unsigned int), "u32");
_Static_assert(__builtin_types_compatible_p(Pgno, u32), "pgno");
_Static_assert(__builtin_offsetof(PgHdr, pgno) == 48, "pgno");
_Static_assert(__builtin_types_compatible_p(__typeof__(((PgHdr *)0)->pgno), u32), "number");
_Static_assert(__builtin_offsetof(PgHdr, pData) == 8, "pData");
_Static_assert(__builtin_types_compatible_p(__typeof__(((PgHdr *)0)->pData), void *), "data");
_Static_assert(__builtin_offsetof(WalWriter, pWal) == 0, "pWal");
_Static_assert(__builtin_types_compatible_p(__typeof__(((WalWriter *)0)->pWal), Wal *), "wal");
_Static_assert(__builtin_types_compatible_p(__typeof__(sqlite3Put4byte), void (u8 *, u32)), "write");
_Static_assert(__builtin_types_compatible_p(__typeof__(walEncodeFrame),
               void (Wal *, u32, u32, u8 *, u8 *)), "encode");
_Static_assert(__builtin_types_compatible_p(__typeof__(walWriteOneFrame),
               int (WalWriter *, PgHdr *, int, sqlite3_int64)), "frame");
_Static_assert(__builtin_types_compatible_p(__typeof__(__builtin_bswap32(0)), u32), "bswap32");
_Static_assert(__builtin_types_compatible_p(__typeof__(memcpy),
               void *(void *, const void *, __typeof__(sizeof 0))), "memcpy");
