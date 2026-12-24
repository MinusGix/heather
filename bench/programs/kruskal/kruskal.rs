/// Let the word at `i` sink below the larger ones.
fn sink(xs: &mut [u64], mut i: usize) {
    while 2 * i + 1 < xs.len() {
        let mut k = 2 * i + 1;
        if k + 1 < xs.len() && xs[k] < xs[k + 1] {
            k += 1;
        }
        if xs[i] >= xs[k] {
            return;
        }
        xs.swap(i, k);
        i = k;
    }
}

fn sort(xs: &mut [u64]) {
    for i in (0..xs.len() >> 1).rev() {
        sink(xs, i);
    }
    for m in (1..xs.len()).rev() {
        xs.swap(0, m);
        sink(&mut xs[..m], 0);
    }
}

fn root(parents: &mut [u32], mut x: u32) -> u32 {
    while parents[x as usize] != x {
        let up = parents[x as usize];
        parents[x as usize] = parents[up as usize];
        x = up;
    }
    x
}

pub fn kruskal(cost: &[u32], a: &[u32], b: &[u32], parents: &mut [u32], keys: &mut [u64]) -> usize {
    for (i, (key, &c)) in keys.iter_mut().zip(cost).enumerate() {
        *key = (c as u64) << 32 | i as u64;
    }
    sort(keys);
    for (i, p) in parents.iter_mut().enumerate() {
        *p = i as u32;
    }
    let mut count = 0;
    for i in 0..keys.len() {
        let road = keys[i] as u32 as usize;
        let (x, y) = (root(parents, a[road]), root(parents, b[road]));
        if x != y {
            parents[x as usize] = y;
            keys[count] = road as u64;
            count += 1;
        }
    }
    count
}

#[export_name = "kruskal"]
unsafe extern "C" fn from_c(cost: *const u32, a: *const u32, b: *const u32, parents: *mut u32, keys: *mut u64, m: usize, n: usize) -> usize {
    use std::slice::{from_raw_parts as read, from_raw_parts_mut as write};
    kruskal(read(cost, m), read(a, m), read(b, m), write(parents, n), write(keys, m))
}
