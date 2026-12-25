//! `heather processor`: what each thing costs on this processor, as a profile for the model that the compiler chooses by.
mod measure;
mod profile;

use super::project::Project;
use profile::Profile;
use std::fmt::Write;

/// A line of /proc/cpuinfo.
fn about(what: &str) -> Option<String> {
    let text = std::fs::read_to_string("/proc/cpuinfo").ok()?;
    text.lines().find_map(|l| { let (key, value) = l.split_once(':')?; (key.trim() == what).then(|| value.trim().to_owned()) })
}

/// The profile that a build chooses by. The option is before the project's line, and without either it is the usual one, which is
/// the same on every computer. When the optimizer asks the model, `Profile::speeds` has the numbers for Heather.
pub fn chosen(option: Option<&str>, project: Option<&Project>) -> Result<String, String> {
    let of_project = || project.and_then(|p| Some((p, p.processor.as_ref()?)));
    match (option, of_project()) {
        (Some(name), _) => Profile::named(name).map(|_| name.to_owned()),
        (None, Some((project, text))) => {
            // A file is beside heather.toml, wherever the command is started.
            let file = project.dir.join(&text.text);
            let name = if file.is_file() { file.display().to_string() } else { text.text.clone() };
            Profile::named(&name).map(|_| text.text.clone()).map_err(|e| project.refuse(text, &e))
        }
        (None, None) => Ok(profile::USUAL.into()),
    }
}

/// What a report about all functions says about it.
pub fn says(name: &str) -> String {
    format!("costs of each thing: {name}{}. No choice rests on them yet\n", if name == profile::USUAL { ", the usual profile" } else { "" })
}

pub fn run(args: &super::Args) -> Result<(), String> {
    if let [path, ..] = args.paths[..] { return Err(super::help::hint("processor", &format!("`{path}` isn't expected here"))) }
    let name = about("model name").unwrap_or("a processor without a name".into());
    let from = args.get("--from").unwrap_or(Profile::like(&about("vendor_id").unwrap_or_default()));
    let before = Profile::named(from)?;
    let caches = measure::caches();
    let measure::Measured { cycles, restless } = measure::measure(if args.has("--quick") { 1 } else { 20 }, &caches)?;
    let mut now = before.clone();
    now.fit(&cycles, &caches)?;
    let out = args.get("--out").unwrap_or("processor.toml");
    std::fs::write(out, now.file(&name, from, &cycles)).map_err(|e| format!("{out}: {e}"))?;

    let count = |p: &Profile, unit: &str| p.count(unit) as u64;
    let number = |p: &Profile, key: &str| p.number("processor", key);
    let rows = [
        ("In one cycle", None),
        ("  instructions", Some([number(&now, "width"), number(&before, "width")])),
        ("  additions", Some([count(&now, "alu"), count(&before, "alu")])),
        ("  shifts", Some([count(&now, "shift"), count(&before, "shift")])),
        ("  multiplications", Some([count(&now, "one"), count(&before, "one")])),
        ("  loads", Some([count(&now, "load"), count(&before, "load")])),
        ("  stores", Some([count(&now, "store_data"), count(&before, "store_data")])),
        ("Cycles for", None),
        ("  a load from the first cache", Some([number(&now, "l1_takes"), number(&before, "l1_takes")])),
        ("  from the second", Some([number(&now, "l2_takes"), number(&before, "l2_takes")])),
        ("  from the third", Some([number(&now, "l3_takes"), number(&before, "l3_takes")])),
        ("  from memory", Some([number(&now, "memory_takes"), number(&before, "memory_takes")])),
        ("  a jump that was guessed wrong", Some([number(&now, "wrong_guess_all"), number(&before, "wrong_guess_all")])),
    ];
    let mut said = format!("{name}\n\n{:34}{:>8}  {from}\n", "", "here");
    for (what, numbers) in rows {
        let _ = match numbers { None => writeln!(said, "{what}"), Some([here, there]) => writeln!(said, "{what:34}{here:>8}  {there}") };
    }
    println!("{said}\nIn Heather: {}\nwrote {out}, which has every number and what each loop took\nIn a project, `processor = \"{out}\"` under [build] names it", now.speeds());
    if restless > cycles.len() / 4 { println!("In {restless} of {} loops the runs differ by more than a tenth, so something else is busy here. Try again when it is quiet, and see whether the numbers stay", cycles.len()) }
    Ok(())
}
