//! An experiment: format files with a line width. `wrap WIDTH OUT FILE…` writes
//! each file below OUT and checks that a second pass changes nothing.
use heather_syntax_v2 as syntax;
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let pack = args[0].ends_with('p');
    let width = args[0].trim_end_matches('p').parse().unwrap();
    for path in &args[2..] {
        let source = std::fs::read_to_string(path).unwrap();
        let once = match syntax::format_width(&source, Some(width), pack) {
            Ok(s) => s,
            Err(_) => { println!("skipped {path}"); continue }
        };
        match syntax::format_width(&once, Some(width), pack) {
            Ok(twice) if twice == once => {}
            Ok(_) => println!("unstable {path}"),
            Err(_) => println!("broken {path}"),
        }
        if syntax::format_source(&source) != syntax::format_source(&once) { println!("differs {path}"); }
        let out = std::path::Path::new(&args[1]).join(path);
        std::fs::create_dir_all(out.parent().unwrap()).unwrap();
        std::fs::write(out, once).unwrap();
    }
}
