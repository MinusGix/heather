//! Pack a snapshot for the iterative traversal in
//! `lib/native/solver/snapshot_native.hthr`. Keep term handles, scopes and
//! proof data on the caller's side of the ABI.

/// Visit visible children before hidden ones, returning each reachable
/// node once. Each node must be reachable from a root. A caller with an
/// incomplete graph can fall back to its own traversal.
pub fn postorder<'a>(
    count: usize,
    roots: &[usize],
    children: impl Fn(usize) -> (&'a [usize], &'a [usize]),
) -> Option<Vec<usize>> {
    const WIDTH: usize = 3;
    let headers = count.checked_add(1)?;
    let mut buf = vec![0u64; headers.checked_mul(WIDTH)?];
    // Header zero stands for all the roots. Its parent marks it visited.
    buf[2] = 1;
    for row in 0..headers {
        let (args, hidden) = if row == 0 { (roots, &[][..]) } else { children(row - 1) };
        let slot = row * WIDTH;
        buf[slot] = buf.len() as u64;
        for &child in args.iter().chain(hidden) {
            if child >= count {
                return None;
            }
            buf.push(((child + 1) * WIDTH) as u64);
        }
        buf[slot + 1] = buf.len() as u64;
    }
    let out = buf.len();
    let fuel = out - WIDTH * headers + headers;
    buf.resize(out + count, 0);
    let end = super::owned::snapshot_order(&mut buf, out as u64, fuel as u64);
    if end != buf.len() as u64 {
        return None;
    }
    // Reuse the consumed cursor slots to check the result is a permutation.
    let mut order = Vec::with_capacity(count);
    for i in out..buf.len() {
        let slot = buf[i] as usize;
        if slot == 0 || slot >= headers * WIDTH || slot % WIDTH != 0 || buf[slot] == 0 {
            return None;
        }
        buf[slot] = 0;
        order.push(slot / WIDTH - 1);
    }
    Some(order)
}
