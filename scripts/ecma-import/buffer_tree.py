"""Check all ESMeta buffer steps, then project the operations by buffer kind.

The second path uses the record field nodes and separates ordinary from
shared storage before lowering the read and write branches. Reconstructing
the source also accounts for each fragment with no structured parse.
"""
from buffer_emit import signature
from call_sites import calls
from creation_tree import steps
from dependencies import Call
from source import (BUFFER_GET, BUFFER_LENGTH, BUFFER_SET, DETACHED, FIXED_BUFFER,
                    GROWABLE, SHARED_BUFFER, SHARED_READ, SIGNIFIER)
from structured import block, reference, require, unwrap


def compare(rule, body, prose, structured):
    lines = steps(body, prose)
    for i, (actual, expected) in enumerate(zip(lines, rule.steps, strict=True), 1):
        require(actual == expected, f"buffer step {i}: JSON produced {actual!r}, expected {expected!r}")
    # Only these three sites are in unparsed fragments. Count them for
    # dependency plans, but never as independently parsed invocations.
    missing = {
        SHARED_READ: [(0, "AgentSignifier", 0)],
        BUFFER_SET: [(1, "IsBigIntElementType", 1), (4, "AgentSignifier", 0)],
    }.get(rule.clause, [])
    reviewed = [s.identity for text in prose for s in calls("1. " + text)]
    require(reviewed == [("operation", name, "", n) for _, name, n in missing],
            "unexpected calls in buffer prose")
    for (index, _, _), site in zip(missing, reviewed, strict=True):
        structured.insert(index, site)
    return [Call(name, n, "") for _, name, n in missing]


def event(body, write):
    # The projection uses canonical names from the pinned trees only.
    if write:
        shared = unwrap(block(body)[-2], "IfStep")["thenStep"]
        record = unwrap(block(shared)[-1], "AppendStep")["elem"]
        order = "order"
    else:
        record = unwrap(block(body)[-4], "LetStep")["expr"]
        order = "order.tag()"
    fields = unwrap(record, "RecordExpression")["fields"]
    values = {"order": order, "noTear": f"typed && t.no_tear({order})", "block": "block",
              "byteIndex": "index", "elementSize": "t.row().size", "rawBytes": "bytes"}
    actual = {unwrap(k, "FieldLiteral")["name"]: values[reference(v)] for k, v in fields}
    require(len(actual) == len(fields), "duplicate event field")
    payload = actual.pop("Payload") if write else None
    require(actual.keys() == {"Order", "NoTear", "Block", "ByteIndex", "ElementSize"}, "unexpected fields")
    args = ", ".join(actual[k] for k in ("Order", "NoTear", "Block", "ByteIndex", "ElementSize"))
    value = f"SharedAccess::mk(agent.id, ex.events(agent.id).len(), {args})"
    return value, payload


def projection(clause, body):
    if clause == SIGNIFIER:
        return "agent.id"
    if clause == DETACHED:
        return "match b { DetachedBuffer(_) => true, _ => false }"
    if clause == FIXED_BUFFER:
        return """match b {
        DetachedBuffer(None) => true,
        LocalBuffer(_, None) => true,
        SharedBuffer(_, None) => true,
        _ => false,
    }"""
    if clause == SHARED_BUFFER:
        return "match b { SharedBuffer(_, _) => true, _ => false }"
    if clause == GROWABLE:
        return "match b { SharedBuffer(_, Some(_)) => true, _ => false }"
    if clause == SHARED_READ:
        access, _ = event(body, False)
        return f"""{{
        let ev := {access};
        let chosen := pick(ev).bytes;
        (chosen, ex.append(agent.id, ReadSharedMemory(ev)).record(ev, chosen))
    }}"""
    if clause == BUFFER_LENGTH:
        return """match b {
        DetachedBuffer(_) => None,
        LocalBuffer(data, _) => Some((data.len(), ex)),
        SharedBuffer(block, None) => Some((block.capacity, ex)),
        SharedBuffer(_, Some(id)) => {
            let r := SharedBlock::mk(id, 8).get_raw_bytes(0, EBigUint64, true, order, agent, ex, pick);
            let n <- EBigUint64.from_raw_bytes(r.fst, agent.little).byte_length();
            Some((n, r.snd))
        },
    }"""
    if clause == BUFFER_GET:
        return """match b {
        DetachedBuffer(_) => None,
        LocalBuffer(data, _) => if ! (index + t.row().size <= data.len()) {
            None
        } else {
            let bytes := data.window(index, index + t.row().size);
            if bytes.len() == t.row().size {
                Some((t.from_raw_bytes(bytes, agent.byte_order(endian)), ex))
            } else { None }
        },
        SharedBuffer(block, _) => if ! (index + t.row().size <= block.capacity) {
            None
        } else {
            let r := block.get_raw_bytes(index, t, typed, order, agent, ex, pick);
            if r.fst.len() == t.row().size {
                Some((t.from_raw_bytes(r.fst, agent.byte_order(endian)), r.snd))
            } else { None }
        },
    }"""
    if clause == BUFFER_SET:
        access, payload = event(body, True)
        return f"""match b {{
        DetachedBuffer(_) => None,
        LocalBuffer(data, limit) => if ! (index + t.row().size <= data.len()) || ! v.has_kind(t.is_bigint()) {{
            None
        }} else {{
            let bytes <- t.to_raw_bytes(v, agent.byte_order(endian), nan);
            Some((LocalBuffer(data.put_window(index, bytes), limit), ex))
        }},
        SharedBuffer(block, id) => if ! (index + t.row().size <= block.capacity) || ! v.has_kind(t.is_bigint()) {{
            None
        }} else {{
            let bytes <- t.to_raw_bytes(v, agent.byte_order(endian), nan);
            let ev := {access};
            Some((SharedBuffer(block, id), ex.append(agent.id, WriteSharedMemory(ev, {payload}))))
        }},
    }}"""
    raise ValueError(f"unrecognized buffer rule {clause}")


def witness(rule, body):
    owner, name, params, _, args = signature(rule.clause)
    rhs = projection(rule.clause, body)
    if rule.clause in (SHARED_READ, SIGNIFIER):
        proof = "Refl()"
    elif rule.clause == FIXED_BUFFER:
        proof = """match b {
        DetachedBuffer(flag) => match flag { _ => Refl() },
        LocalBuffer(_, flag) => match flag { _ => Refl() },
        SharedBuffer(_, flag) => match flag { _ => Refl() },
    }"""
    elif rule.clause in (GROWABLE, BUFFER_LENGTH):
        proof = """match b {
        SharedBuffer(_, flag) => match flag { _ => Refl() },
        _ => Refl(),
    }"""
    else:
        proof = "match b { _ => Refl() }"
    return f"""theorem ESMeta::{name}_agrees({params}):
    {owner}::{name}({args}) = {rhs}
{{
    {proof}
}}"""
