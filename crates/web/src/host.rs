//! The protocol the WebAssembly exports speak, as safe Rust.
//!
//! A call moves bytes both ways through two buffers the module owns: the
//! page asks for an input buffer of a length (`input`), writes its request's
//! text there, calls an operation, and reads the answer, JSON, from the output
//! buffer. Where a request has two strings (a module's name and its source)
//! they are written back to back and the call says where the first ends.
//!
//! Everything here is ordinary Rust over `&[u8]` and is tested natively; the
//! exports (`exports.rs`) only forward to it. `web/src/heather.js` is the
//! other side.

use crate::json::Json;
use crate::{Session, World, parse_world};

#[derive(Default)]
pub struct Host {
    pub session: Session,
    world: Option<World>,
    input: Vec<u8>,
    output: Vec<u8>,
}

impl Host {
    pub fn new() -> Self {
        Self::default()
    }

    /// The input buffer, `len` bytes long, for the page to write a request in.
    pub fn input(&mut self, len: usize) -> &mut Vec<u8> {
        self.input.clear();
        self.input.resize(len, 0);
        &mut self.input
    }

    pub fn output(&self) -> &[u8] {
        &self.output
    }

    /// The input, split after `first` bytes, each half as text.
    fn split(&self, first: usize) -> (String, String) {
        let first = first.min(self.input.len());
        let (a, b) = self.input.split_at(first);
        (String::from_utf8_lossy(a).into_owned(), String::from_utf8_lossy(b).into_owned())
    }

    fn answer(&mut self, value: Json) -> usize {
        self.output = value.render().into_bytes();
        self.output.len()
    }

    /// Input: a module's name (`name_len` bytes) then its source.
    pub fn set_file(&mut self, name_len: usize) {
        let (name, src) = self.split(name_len);
        self.session.set_file(&name, &src);
    }

    /// Input: a module's name (`name_len` bytes) then its semantic image,
    /// as `heather web-bundle` ships it ([`Session::set_image`]).
    pub fn set_image(&mut self, name_len: usize) {
        let first = name_len.min(self.input.len());
        let name = String::from_utf8_lossy(&self.input[..first]).into_owned();
        let image = self.input[first..].to_vec();
        self.session.set_image(&name, image);
    }

    /// Input: a module's name (`name_len` bytes) then the modules it imports,
    /// one a line, as the bundle's manifest resolved them
    /// ([`Session::set_imports`]).
    pub fn set_imports(&mut self, name_len: usize) {
        let (name, imports) = self.split(name_len);
        self.session.set_imports(&name, imports.lines().filter(|m| !m.is_empty()).map(str::to_string).collect());
    }

    /// Replay images without the kernel's re-check (`on` nonzero), or with
    /// it ([`Session::set_trust_images`]).
    pub fn set_trust_images(&mut self, on: u32) {
        self.session.set_trust_images(on != 0);
    }

    /// Input: modules, one a line, in dependency order. Output:
    /// `{verified, missing, loads}` ([`Session::verify`]; `loads` as
    /// [`Self::loads`] answers them).
    pub fn verify(&mut self) -> usize {
        let input = String::from_utf8_lossy(&self.input).into_owned();
        let modules: Vec<String> = input.lines().filter(|m| !m.is_empty()).map(str::to_string).collect();
        let verification = self.session.verify(&modules);
        let answer = Json::Obj(vec![
            ("verified", Json::Bool(verification.verified)),
            ("missing", Json::Arr(verification.missing.iter().map(Json::str).collect())),
            ("loads", Json::Arr(verification.loads.iter().map(load_json).collect())),
        ]);
        self.answer(answer)
    }

    /// Output: how the last check's imports were loaded, in order:
    /// `[{module, replayed, refused, trusted, micros: {decode, move, replay}}]`
    /// ([`Session::loads`]; a module checked from source has its time in
    /// `replay`).
    pub fn loads(&mut self) -> usize {
        let loads = self.session.loads().iter().map(load_json).collect();
        self.answer(Json::Arr(loads))
    }

    /// Input: a module's name.
    pub fn remove_file(&mut self) {
        let (name, _) = self.split(usize::MAX);
        self.session.remove_file(&name);
    }

    pub fn clear(&mut self) {
        self.session.clear();
    }

    /// Input: a module's name. Output: its report.
    pub fn check(&mut self) -> usize {
        let (name, _) = self.split(usize::MAX);
        let report = self.session.check(&name);
        self.answer(report.to_json())
    }

    /// Input: a module's name (`name_len` bytes) then a source to check as
    /// it. Output: the report.
    pub fn check_text(&mut self, name_len: usize) -> usize {
        let (name, src) = self.split(name_len);
        let report = self.session.check_text(&name, &src);
        self.answer(report.to_json())
    }

    /// Input: a world file. Output: the world, each level with its
    /// inventory, or `{"error": …}`. The world is kept for
    /// [`Host::check_level`]. The worlds it imports are read from the
    /// session's modules of their names, so set those first.
    pub fn load_world(&mut self) -> usize {
        let (src, _) = self.split(usize::MAX);
        match parse_world(&src) {
            Ok(world) => {
                let (imported, upstream) = crate::inventory::worlds_under(&world, |id| self.session.file(id));
                let json = crate::inventory::world_json(&world, &imported, &upstream);
                self.world = Some(world);
                self.answer(json)
            }
            Err(e) => {
                self.world = None;
                self.answer(Json::Obj(vec![("error", Json::str(e.to_string()))]))
            }
        }
    }

    /// Input: a body for level `level` of the loaded world. Output: the
    /// level report, or `{"error": …}`.
    pub fn check_level(&mut self, level: usize) -> usize {
        let (body, _) = self.split(usize::MAX);
        let Some(level) = self.world.as_ref().and_then(|w| w.levels.get(level)).cloned() else {
            return self.answer(Json::Obj(vec![("error", Json::str(format!("no level {level} in the loaded world")))]));
        };
        let report = self.session.check_level(&level, &body);
        self.answer(report.to_json())
    }

    /// Output: the goal at UTF-16 offset `utf16` of the last text checked
    /// (a level's assembled text: the page adds `body_at`), or `null`.
    pub fn goal_at(&mut self, utf16: usize) -> usize {
        let goal = self.session.goal_at(utf16);
        self.answer(goal.map_or(Json::Null, |goal| goal.to_json()))
    }

    /// Output: the type at UTF-16 offset `utf16` of the last text checked,
    /// or `null`.
    pub fn type_at(&mut self, utf16: usize) -> usize {
        let at = self.session.type_at(utf16);
        self.answer(at.map_or(Json::Null, |at| at.to_json()))
    }

    /// Output: what this build is.
    pub fn version(&mut self) -> usize {
        self.answer(Json::Obj(vec![
            ("name", Json::str("heather-web")),
            ("version", Json::str(env!("CARGO_PKG_VERSION"))),
            ("target", Json::str(std::env::consts::ARCH)),
            ("sat", Json::Bool(!cfg!(target_family = "wasm"))),
        ]))
    }
}

fn load_json(load: &crate::ModuleLoad) -> Json {
    Json::Obj(vec![
        ("module", Json::str(&load.module)),
        ("replayed", Json::Bool(load.replayed)),
        ("refused", Json::opt_str(load.refused.as_deref())),
        ("trusted", Json::Bool(load.trusted)),
        (
            "micros",
            Json::Obj(vec![
                ("decode", Json::Num(load.micros[0])),
                ("move", Json::Num(load.micros[1])),
                ("replay", Json::Num(load.micros[2])),
            ]),
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(host: &mut Host, text: &str) {
        host.input(text.len()).copy_from_slice(text.as_bytes());
    }

    fn out(host: &Host) -> String {
        String::from_utf8(host.output().to_vec()).unwrap()
    }

    #[test]
    fn a_module_set_through_the_buffers_checks() {
        let mut host = Host::new();
        write(&mut host, "mainfn one() → Nat { Succ(Zero) }");
        host.set_file(4);
        write(&mut host, "main");
        let n = host.check();
        assert_eq!(n, host.output().len());
        assert!(out(&host).starts_with(r#"{"ok":true,"modules":["main"]"#), "{}", out(&host));
    }

    #[test]
    fn the_goal_and_type_at_a_position_come_back_as_json() {
        let mut host = Host::new();
        let src = "theorem t(n: Nat): n = n {\n    refl\n}\n";
        write(&mut host, &format!("main{src}"));
        host.check_text(4);
        let refl = src.find("refl").unwrap();
        host.goal_at(refl);
        assert!(out(&host).contains(r#""statement":"n = n""#), "{}", out(&host));
        assert!(out(&host).contains(r#"["n","Nat"]"#), "{}", out(&host));
        host.type_at(refl);
        assert!(out(&host).contains(r#""expected":"n = n""#), "{}", out(&host));
        host.goal_at(0);
        assert_eq!(out(&host), "null");
    }

    #[test]
    fn a_missing_world_level_is_an_error_answer() {
        let mut host = Host::new();
        write(&mut host, "refl");
        host.check_level(3);
        assert!(out(&host).contains("no level 3"));
    }
}
