//! The WebAssembly exports: each forwards to [`Host`], whose doc describes
//! the protocol. Built for WebAssembly only (`lib.rs`).
//!
//! The one `unsafe` here is the attribute: an export keeps its name with
//! `#[unsafe(no_mangle)]`, which promises no other symbol of that name
//! exists. No pointer is ever dereferenced on this side: `heather_input`
//! hands the page the address of a buffer the module owns, the page writes
//! the request there, and the next call reads the buffer as an ordinary
//! `Vec`. A module instance is single-threaded (no threads on this target,
//! and a page drives one instance from one worker), so the `thread_local!`
//! is the whole state.
//!
//! One import, `heather.interrupted`, answers whether the page wants the
//! running check to stop (`issues/wasm-check-cancellation.md`): the page's
//! worker reads it from a `SharedArrayBuffer` the page writes to while the
//! worker is busy. [`heather_watch_interrupt`] turns asking it on.
#![allow(unsafe_code)]

use std::cell::RefCell;

use crate::host::Host;

thread_local! {
    static HOST: RefCell<Host> = RefCell::new(Host::new());
}

fn with<T>(f: impl FnOnce(&mut Host) -> T) -> T {
    HOST.with(|host| f(&mut host.borrow_mut()))
}

#[link(wasm_import_module = "heather")]
unsafe extern "C" {
    /// Nonzero once the page asks the running check to stop.
    fn interrupted() -> i32;
}

/// Ask the page's `heather.interrupted` during every check from now on
/// (`on` nonzero), or stop asking. A page that cannot share memory with its
/// worker leaves it off and keeps its watchdog.
#[unsafe(no_mangle)]
pub extern "C" fn heather_watch_interrupt(on: u32) {
    let asked: Option<crate::Interrupt> =
        (on != 0).then(|| std::rc::Rc::new(|| unsafe { interrupted() } != 0) as crate::Interrupt);
    with(|host| host.session.set_interrupt(asked));
}

/// The address of a `len`-byte input buffer for the next request.
#[unsafe(no_mangle)]
pub extern "C" fn heather_input(len: usize) -> *mut u8 {
    with(|host| host.input(len).as_mut_ptr())
}

/// The address of the last answer; [`heather_output_len`] is its length.
#[unsafe(no_mangle)]
pub extern "C" fn heather_output() -> *const u8 {
    with(|host| host.output().as_ptr())
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_output_len() -> usize {
    with(|host| host.output().len())
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_set_file(name_len: usize) {
    with(|host| host.set_file(name_len));
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_set_image(name_len: usize) {
    with(|host| host.set_image(name_len));
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_set_imports(name_len: usize) {
    with(|host| host.set_imports(name_len));
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_loads() -> usize {
    with(Host::loads)
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_set_trust_images(on: u32) {
    with(|host| host.set_trust_images(on));
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_verify() -> usize {
    with(Host::verify)
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_remove_file() {
    with(Host::remove_file);
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_clear() {
    with(Host::clear);
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_check() -> usize {
    with(Host::check)
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_check_text(name_len: usize) -> usize {
    with(|host| host.check_text(name_len))
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_load_world() -> usize {
    with(Host::load_world)
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_check_level(level: usize) -> usize {
    with(|host| host.check_level(level))
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_goal_at(utf16: usize) -> usize {
    with(|host| host.goal_at(utf16))
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_type_at(utf16: usize) -> usize {
    with(|host| host.type_at(utf16))
}

#[unsafe(no_mangle)]
pub extern "C" fn heather_version() -> usize {
    with(Host::version)
}
