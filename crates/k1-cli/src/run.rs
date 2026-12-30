//! `heather run` starts the program that a file has, or runs a proved `Standalone` CLI runner
//! for one function.
pub(super) mod start;

use super::{Workspace, build::{Export, main_of, native::{program, runner}}, project};
use heather_k1_modules::files::label;
use std::{fs, path::PathBuf};

/// Start the program of a file, or of this project. It has this terminal, and its status is ours.
pub fn program(file: Option<&str>, args: &[&str]) -> Result<i32, String> {
    let (work, file) = match file {
        Some(file) => {
            let paths = super::Args::parse(&[file], &[], &[])?;
            (project::work(&paths)?.pop().ok_or("expected one file")?, PathBuf::from(file))
        }
        None => {
            let project = project::current().map_err(|e| if e == project::NO_PROJECT { format!("{e}\nTo run a file that is in no project, name it: `heather run file.hthr`.") } else { e })?;
            let (roots, file) = (project.roots()?, project.src().join("main.hthr"));
            (project::Work { project: Some(project), roots, files: vec![] }, file)
        }
    };
    let main = main_of(&file);
    let source = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", label(&file)))?;
    if !program::there(&source) {
        return Err((main.refuse)("this file has no `fn main`, so there is no program to start.\nTo call another function, name it, as in `heather run main::sum 10,20,12`"))
    }
    let made = program::make(&Workspace::new(None, work.cache())?, &work.roots, &main, false, program::Options::default())?;
    start::program(&made.file, args)
}

/// Compile/cache a proved `Standalone` CLI runner for `function` and execute it with `args`.
pub fn run(function: &str, args: &[&str]) -> Result<i32, String> {
    let refuse = |message: &str| message.to_owned();
    // `file.hthr::f` works anywhere, and `module::f` in a project.
    let (work, export) = match function.find(".hthr::") {
        Some(at) => {
            let (file, name) = (&function[..at + 5], &function[at + 7..]);
            let paths = super::Args::parse(&[file], &[], &[])?;
            let work = project::work(&paths)?.pop().ok_or("expected one file")?;
            (work, Export { entry: file.into(), name, prefix: &function[..at + 7], refuse: Box::new(refuse) })
        }
        None => {
            let project = project::current().map_err(|e| if e == project::NO_PROJECT {
                format!("{e}\nTo run a function of a file that is in no project, name both: `heather run file.hthr::{function}`.")
            } else { e })?;
            let roots = project.roots()?;
            let export = Export::named(function, &roots, Box::new(refuse))?;
            (project::Work { project: Some(project), roots, files: vec![] }, export)
        }
    };
    let workspace = Workspace::new(None, work.cache())?;
    let binary = runner::make(&workspace, &work.roots, &export, function)?;
    start::program(&binary, args)
}
