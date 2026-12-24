---
title: Encoders and decoders with a proved round trip, built from parts
status: open
labels: [encoding,native,x86]
area: mathematics
milestone: [none]
created: 2026-11-09
updated: 2026-12-24
---

Many formats are written and read back: instructions, object files, UTF-8,
numbers in text, network records. For each we want one theorem: reading what
was written gives the value back, whatever comes after it.

```
decode(encode(a) ++ rest) = Some((a, rest))
```

Today each format proves this for itself. UTF-8 has it
(`lib/std/text/utf8.hthr`: `decode_char_encode_char`, `decode_encode`,
`encode_decode`), words have it (`of_bytes_le_bytes_le` in
`lib/std/data/bitvec/bytes.hthr`), and the x86 model has a large development of
its own under `lib/x86/Proofs/Encode`. Nothing is shared.

## What is needed

- **A codec**: an encoder, a decoder for the start of a byte list, the theorem
  above, and where it holds the other direction, that only one spelling is
  accepted.
- **Ways to combine codecs**, each proved once: a word in either byte order, bit
  fields, one after the other, a tag that chooses, a list with its length in
  front. A length or value that doesn't fit is refused and never cut off.
- **Records.** A generator writes the codec of a flat record from the codecs of
  its fields, in the order they are declared, with its size. It names the
  field whose codec is missing, and refuses pointers and recursion. A codec
  written by hand stays possible.

This is about bytes on a disk or a wire. How a value lies in memory is a
different question ([[datarepr-separation]]).

## Done when

One record of the object file format ([[elf64-structured-image]]) and one
unrelated record have their codec from this library, with sizes and round
trips.

Background: Rendel and Ostermann, *Invertible syntax descriptions*; Narcissus
(ICFP 2019); `docs/surveys/native-mathematics-survey.md` §8.

The text before the move to K1: `git show legacy-final-2026-12:issues/codec-round-trips.md`.

## From merged issues

- [[binary-encoding-trait]]: A record's codec states byte order, field order, padding and size. Decoding laws are asked for only where there is a decoder.
