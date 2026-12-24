pub fn automaton(table: &[[u8; 256]], xs: &[u8], accepts: u8) -> usize {
    let (mut state, mut longest) = (1, 0);
    for (i, x) in xs.iter().enumerate() {
        state = table[state as usize][*x as usize];
        if state == 0 {
            break;
        }
        if state >= accepts {
            longest = i + 1;
        }
    }
    longest
}

#[export_name = "automaton"]
unsafe extern "C" fn from_c(table: *const [u8; 256], xs: *const u8, n: usize, states: usize, accepts: usize) -> usize {
    automaton(std::slice::from_raw_parts(table, states), std::slice::from_raw_parts(xs, n), accepts as u8)
}
