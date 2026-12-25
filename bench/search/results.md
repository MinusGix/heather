# Heather's search next to ripgrep

Written by `scripts/search-race`. [What each number is](README.md).

2026-12-25 01:06 UTC, commit ce73f4b88  
Intel(R) Xeon(R) Processor @ 2.10GHz, one thread  
rg 16.0.0, grep (GNU grep) 3.11

The texts are made from commit 082b5205a: `source` 78 MB, `english` 23 MB, `log` 12 MB.

## Whole programs, in milliseconds

| text | looked for |  | lines | rg | grep | ours | ours ÷ rg |
|---|---|---|--:|--:|--:|--:|--:|
| source | `theorem` | frequent | 49,364 | 25.7 | 62.1 | 26.9 | **1.0** |
| source | `umbrella` | rare | 61 | 18.9 | 61.7 | 19.9 | **1.1** |
| source | `ferret` | isn't there | 0 | 21.4 | 75.4 | 20.1 | **0.9** |
| source | `[0-9]+\.[0-9]+` | a number with a dot in it | 21,973 | 52.5 | 69.9 | 121.6 | **2.3** |
| source | `\btheorem\b` | a word that stands alone | 46,056 | 28.1 | 63.2 | 43.1 | **1.5** |
| source | `[A-Z][0-9][A-Z]` | no letter is sure, and it is rare | 4,226 | 154.0 | 102.8 | 161.9 | **1.1** |
| english | `the` | in two of five lines | 138,446 | 28.4 | 44.6 | 20.8 | **0.7** |
| english | `umbrella` | rare | 61 | 7.0 | 20.2 | 6.3 | **0.9** |
| english | `ferret` | isn't there | 0 | 8.4 | 24.9 | 6.0 | **0.7** |
| log | `issues/` | in one of four lines | 75,104 | 13.6 | 16.3 | 8.0 | **0.6** |
| log | `quicksort` | rare | 456 | 5.3 | 11.0 | 3.7 | **0.7** |
| log | `ferret` | isn't there | 0 | 6.0 | 13.5 | 4.1 | **0.7** |
| an empty file |  | only starting |  | 2.9 | 1.3 | 1.3 |  |

The same with other choices:

| text | looked for | rg without `mmap` | ours with `mmap` | ours, 4 KB at a time | our frame, with what rg searches with | ours, the table alone | the table with a loop for its start |
|---|---|--:|--:|--:|--:|--:|--:|
| source | `theorem` | 31.2 | 27.2 | 28.5 | 22.1 |  |  |
| source | `umbrella` | 22.6 | 20.8 | 23.5 | 17.9 |  |  |
| source | `ferret` | 24.0 | 20.5 | 24.8 | 19.7 |  |  |
| source | `[0-9]+\.[0-9]+` | 57.3 | 112.1 | 122.8 | 50.5 | 172.4 | 86.9 |
| source | `\btheorem\b` | 33.3 | 42.7 | 49.4 | 28.7 | 172.4 | 260.6 |
| source | `[A-Z][0-9][A-Z]` | 167.5 | 154.1 | 167.0 | 160.4 | 163.1 | 95.0 |
| english | `the` | 29.2 | 21.2 | 23.8 | 20.8 |  |  |
| english | `umbrella` | 7.5 | 6.1 | 7.3 | 5.4 |  |  |
| english | `ferret` | 8.8 | 7.0 | 7.6 | 6.3 |  |  |
| log | `issues/` | 12.3 | 8.2 | 9.6 | 7.3 |  |  |
| log | `quicksort` | 5.4 | 3.6 | 4.7 | 3.5 |  |  |
| log | `ferret` | 5.9 | 4.2 | 5.3 | 3.9 |  |  |

Only reading and printing, all of the text, 4 KB at a time ([cat.hthr](cat.hthr)) or 128 KB (`cat`):

| text | `cat` | ours, all in Heather |
|---|--:|--:|
| log | 4.6 | 4.0 |
| english | 6.7 | 10.0 |
| source | 22.7 | 37.0 |

## Only the search, in cycles for a byte

The text is in memory already, and nothing is printed.

| text | looked for | `find_word` | Rust's `memchr` | C's `memmem` | a table for the word |
|---|---|--:|--:|--:|--:|
| source | `theorem` | 0.62 | 0.56 | 1.36 | 6.43 |
| source | `umbrella` | 0.46 | 0.28 | 0.92 | 6.21 |
| source | `ferret` | 0.58 | 0.46 | 1.54 | 6.37 |
| english | `the` | 1.66 | 1.29 | 2.34 | 7.68 |
| english | `umbrella` | 0.28 | 0.20 | 0.69 | 6.17 |
| english | `ferret` | 0.25 | 0.24 | 0.82 | 6.11 |
| log | `issues/` | 0.91 | 0.82 | 1.29 | 7.42 |
| log | `quicksort` | 0.17 | 0.18 | 0.44 | 6.13 |
| log | `ferret` | 0.20 | 0.18 | 0.74 | 6.36 |

| text | looked for | a word, then the table | the table alone | with a loop for its start | only around the dot | Rust's `regex` | the table in C | its start too, in C |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| source | `[0-9]+\.[0-9]+` | 4.88 | 6.38 | 3.81 | 1.22 | 1.75 | 6.85 | 3.18 |
| source | `\btheorem\b` | 1.25 | 6.87 | 10.25 |  | 0.51 | 7.31 | 12.10 |
| source | `[A-Z][0-9][A-Z]` | 6.23 | 6.22 | 4.29 |  | 6.73 | 6.62 | 3.70 |

## Where the time goes, in milliseconds

From about 40,000 samples for each line. The first number is rg's, the second ours.

| text | looked for | starting | reading | unmapping | finding the word | the table | around each line | ends of lines | printing |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|
| source | `theorem` | 2.4 / 1.3 | 1.7 / 12.5 | 1.2 / 0.0 | 10.9 / 7.5 | 0.0 / 0.0 | 1.1 / 0.2 | 2.6 / 1.7 | 5.9 / 3.7 |
| source | `umbrella` | 2.5 / 1.3 | 1.7 / 13.6 | 1.2 / 0.0 | 12.8 / 4.9 | 0.0 / 0.0 | 0.5 / 0.0 | 0.0 / 0.0 | 0.1 / 0.1 |
| source | `ferret` | 2.8 / 1.3 | 1.9 / 13.7 | 1.3 / 0.0 | 14.7 / 5.0 | 0.0 / 0.0 | 0.6 / 0.0 | 0.0 / 0.0 | 0.1 / 0.0 |
| source | `[0-9]+\.[0-9]+` | 2.7 / 1.5 | 1.8 / 13.2 | 0.1 / 0.1 | 11.4 / 8.4 | 14.4 / 78.1 | 2.9 / 3.8 | 16.5 / 15.2 | 2.9 / 1.4 |
| source | `\btheorem\b` | 2.5 / 1.4 | 1.7 / 12.6 | 1.2 / 0.0 | 11.6 / 6.0 | 1.9 / 17.5 | 1.3 / 0.5 | 2.1 / 1.6 | 5.9 / 3.4 |
| source | `[A-Z][0-9][A-Z]` | 2.8 / 1.5 | 2.0 / 12.8 | 1.3 / 0.0 | 0.0 / 0.0 | 145.7 / 145.9 | 0.8 / 0.1 | 0.3 / 0.8 | 1.2 / 0.7 |
| english | `the` | 2.1 / 1.1 | 0.7 / 3.6 | 0.5 / 0.0 | 5.6 / 5.8 | 0.0 / 0.0 | 1.9 / 0.4 | 5.9 / 4.7 | 11.6 / 5.1 |
| english | `umbrella` | 2.0 / 1.1 | 0.6 / 3.4 | 0.4 / 0.0 | 3.4 / 1.7 | 0.0 / 0.0 | 0.5 / 0.0 | 0.0 / 0.0 | 0.1 / 0.0 |
| english | `ferret` | 2.2 / 1.1 | 0.7 / 3.1 | 0.4 / 0.0 | 4.5 / 1.8 | 0.0 / 0.0 | 0.5 / 0.0 | 0.0 / 0.0 | 0.1 / 0.0 |
| log | `issues/` | 2.0 / 1.0 | 0.5 / 2.0 | 0.3 / 0.0 | 2.7 / 2.6 | 0.0 / 0.0 | 1.2 / 0.1 | 2.1 / 0.8 | 4.8 / 1.4 |
| log | `quicksort` | 2.1 / 1.3 | 0.4 / 1.7 | 0.3 / 0.0 | 1.7 / 0.7 | 0.0 / 0.0 | 0.5 / 0.0 | 0.0 / 0.0 | 0.1 / 0.0 |
| log | `ferret` | 2.5 / 1.3 | 0.5 / 1.7 | 0.4 / 0.0 | 1.8 / 1.0 | 0.0 / 0.0 | 0.6 / 0.0 | 0.0 / 0.0 | 0.1 / 0.0 |
