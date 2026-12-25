//! Try rules that `heather fmt` doesn't follow yet: `next RULES OUT FILE…` writes each file
//! below OUT. RULES are names such as `heads,chains`, or `all`. It says what changes, whether a
//! second pass changes more, and whether it is still the same program.
use heather_syntax_v2::{self as syntax, Rules};
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rules = Rules::named(&args[0]).expect("names of rules, such as heads,chains or all");
    let (mut files, mut lines) = (0, 0);
    for path in &args[2..] {
        let source = std::fs::read_to_string(path).unwrap();
        let once = match syntax::format_by(&source, &rules) {
            Ok(s) => s,
            Err(e) => { println!("broken {path}: {e:?}"); continue }
        };
        match syntax::format_by(&once, &rules) {
            Ok(twice) if twice == once => {}
            Ok(_) => println!("unstable {path}"),
            Err(e) => println!("broken {path}: {e:?}"),
        }
        let words = |s: &str| {
            let ast = syntax::parse_file(s);
            ast.tokens.iter().filter(|t| !matches!(t.kind, syntax::Kind::Comma | syntax::Kind::LParen | syntax::Kind::RParen | syntax::Kind::Hole))
                .map(|t| s[t.span].replace("->", "→")).collect::<Vec<_>>()
        };
        if words(&source) != words(&once) { println!("differs {path}"); }
        if source != once {
            files += 1;
            let had: std::collections::BTreeSet<_> = source.lines().map(str::trim).collect();
            lines += once.lines().filter(|l| !had.contains(l.trim())).count();
        }
        let out = std::path::Path::new(&args[1]).join(path);
        std::fs::create_dir_all(out.parent().unwrap()).unwrap();
        std::fs::write(out, once).unwrap();
    }
    println!("{files} of {} files change, {lines} lines are new", args.len() - 2);
}
