"""Small changes to a preprocessed worker, all within one full function range."""

import re

from k1 import require

WITNESSES = ("early", "both", "signal")
ACCEPTED = ("renamed", "reordered", "inverted")
POOL_LOCK = b"uv_mutex_lock(&mutex);"
POOL_FREE = b"uv_mutex_unlock(&mutex);"
LOOP_LOCK = b"uv_mutex_lock(&w->loop->wq_mutex);"
LOOP_FREE = b"uv_mutex_unlock(&w->loop->wq_mutex);"
WORK = b"w->work(w);"
SIGNAL = b"uv_cond_signal(&cond);"
SEND = b"uv_async_send(&w->loop->wq_async);"
WAIT = b"uv_cond_wait(&cond, &mutex);"


def replace(src, old, new):
    require(src.count(old) == 1, f"expected a unique {old!r}")
    return src.replace(old, new)


def swap(src, first, second):
    pair = re.compile(re.escape(first) + rb"(\s+)" + re.escape(second))
    edited, count = pair.subn(lambda m: second + m[1] + first, src)
    require(count == 1, f"expected one adjacent pair {first!r}, {second!r}")
    return edited


def changes(src):
    # The first three are the witnesses in threadpool/broken.hthr.
    variants = dict(early=swap(src, WORK, LOOP_LOCK),
                    both=swap(src, LOOP_FREE, POOL_LOCK))
    variants["signal"] = swap(src, SIGNAL, POOL_FREE)
    variants["send"] = swap(src, SEND, LOOP_FREE)
    variants["wait"] = replace(src, WAIT, POOL_FREE + b" " + WAIT + b" " + POOL_LOCK)
    variants["exit"] = replace(src, b"break;", b"continue;")
    variants["leak"] = replace(src, b"break;", POOL_LOCK + b" break;")
    require(src.count(POOL_LOCK) == 2, "expected the initial lock and the back edge")
    variants["initial"] = src.replace(POOL_LOCK, b"", 1)
    variants["next"] = b"".join(src.rsplit(POOL_LOCK, 1))
    variants["slow"] = replace(src, b"uv__queue_insert_tail(&wq, q);",
                               b"uv__queue_insert_tail(&wq, q); " + POOL_FREE)
    append = b"uv__queue_insert_tail(&w->loop->wq, &w->wq);"
    variants["clear"] = replace(replace(src, LOOP_LOCK, b""), append, LOOP_LOCK + b" " + append)
    variants["renamed"] = re.sub(rb"\bq\b", b"selected_node", src)
    variants["reordered"] = swap(src, b"uv__queue_init(q);", b"is_slow_work = 0;")
    # This changes behavior, but deliberately preserves lock order.
    variants["inverted"] = replace(src, b"if (idle_threads > 0)", b"if (!(idle_threads > 0))")
    require(len({src, *variants.values()}) == 1 + len(variants), "edits must all be distinct")
    return variants
