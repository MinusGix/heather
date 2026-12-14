//! Library modules replayed from semantic images instead of elaborated from
//! source (`issues/wasm-library-images.md`): the same `.hmi` artifacts
//! `heather check --cache` writes, shipped by `heather web-bundle`.
//!
//! An image was elaborated over its module's own canonical world, which is
//! rarely the session's world, so it is moved here by module: its world
//! record names the modules it was built over, in order, and each of them
//! must already be loaded here, at whatever position. Nothing about it is
//! trusted:
//!
//! - its dependency identity must be the interface hashes of the modules
//!   loaded here under those names, in the record's order, so it was built
//!   over exactly what this session holds;
//! - its cache key must be the one this source has over those dependencies,
//!   so it is the image *of the source the session shows*, not of an older
//!   one a stale bundle kept;
//! - and the replay re-checks every binding in the kernel
//!   (`Elaborator::replay_module_delta`). A page has no verdict store, and a
//!   downloaded image is untrusted input.
//!
//! A refusal leaves the elaborator as it was, and the caller checks the
//! module from source instead.
//!
//! The one exception is a session told to trust its images
//! ([`crate::Session::set_trust_images`]), which skips the third point, the
//! kernel's re-check, for about a tenth of the time. That is the page's
//! fast answer, and only that: another session, in another worker, replays
//! the same modules with the re-check ([`crate::Session::verify`]). The
//! page calls nothing verified or solved until it agrees
//! (docs/infrastructure/web-build-design.md §3.4).

use std::collections::HashMap;
use std::sync::Arc;

use heather_cache::module_image::{ImageFreshness, ModuleCacheKey, ModuleImageCache};
use heather_elab::gate::{GateItem, KernelGate};
use heather_elab::{Elaborator, LintProfile, ModuleDependencyIdentity, ModuleImageLimits, RelocationTarget};
use heather_kernel::term::{GlobalBinding, GlobalCtx};

/// A module the session's world holds: where its bindings start, how many
/// there are, and its interface hash when it was replayed from an image (a
/// module checked from source has none, so no image above it can be moved
/// over it).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Placed {
    pub start: usize,
    pub len: usize,
    pub interface: Option<[u8; 32]>,
}

/// Replay `bytes`, an image of module `name` whose source is `src`, into
/// `elab`, whose world is the prelude (`prelude` bindings) and then the
/// modules `placed` describes. The image's interface hash, or why it was
/// refused; `micros` gets how long each phase took (decode, move, replay),
/// as far as it went. With `trust`, the kernel does not re-check it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn replay(
    elab: &mut Elaborator,
    name: &str,
    src: &str,
    bytes: &[u8],
    prelude: usize,
    placed: &HashMap<String, Placed>,
    micros: &mut [u64; 3],
    trust: bool,
) -> Result<[u8; 32], String> {
    let mut clock = std::time::Instant::now();
    let mut lap = |phase: usize| {
        micros[phase] = u64::try_from(clock.elapsed().as_micros()).unwrap_or(u64::MAX);
        clock = std::time::Instant::now();
    };
    let key = ModuleImageCache::key_of(bytes).ok_or("it is not a module image")?;
    let base = ModuleImageCache::world_base_of(bytes).ok_or("it records no world to move it from")?;
    // A stand-in prefix as long as the world it was built over: decoding
    // reads only its length, and the move replaces it.
    let base = usize::try_from(base).ok().filter(|&b| b <= 1 << 28).ok_or("its world is implausibly long")?;
    let stand_in = GlobalCtx::new(vec![GlobalBinding::Ctx; base]);
    let loaded = ModuleImageCache::decode(
        bytes.to_vec(),
        key,
        stand_in,
        src.len(),
        ImageFreshness::AcceptStale,
        ModuleImageLimits::default(),
    )
    .map_err(|e| format!("it does not decode: {e}"))?
    .ok_or("it does not decode")?;
    if loaded.delta.module() != name {
        return Err(format!("it is an image of `{}`", loaded.delta.module()));
    }
    if loaded.refusals != 0 {
        return Err("its declarations include expected refusals".into());
    }
    let world = loaded.world.as_ref().ok_or("it records no world to move it from")?;

    // The old world, module by module, and where each sits here.
    let mut ranges = Vec::with_capacity(world.modules.len());
    let mut identities = Vec::with_capacity(world.modules.len());
    let mut at = prelude;
    for module in &world.modules {
        // The CLI's name for the prelude's bindings (`semantic.rs`,
        // `BASE_MODULE`): this world starts with them too, and the length
        // check below holds the two preludes to one length.
        if module == "<base>" {
            continue;
        }
        let here = placed.get(module).ok_or_else(|| format!("it was built over `{module}`, which is not loaded"))?;
        let interface = here.interface.ok_or_else(|| format!("it was built over `{module}`, which was checked from source"))?;
        ranges.push((at, at + here.len, here.start));
        identities.push(interface);
        at += here.len;
    }
    if at != base {
        return Err("its world is not the prelude and the modules it names".into());
    }
    let dependencies = ModuleDependencyIdentity::new(identities);
    if loaded.delta.dependencies() != &dependencies {
        return Err("it was built over other versions of its imports".into());
    }
    let of_source = [LintProfile::Stdlib, LintProfile::Default]
        .into_iter()
        .any(|lints| ModuleCacheKey::for_source(name, src, &dependencies, lints) == key);
    if !of_source {
        return Err("it is not an image of this source".into());
    }
    lap(0);

    let ranges = Arc::new(ranges);
    let map = {
        let ranges = Arc::clone(&ranges);
        move |old: usize| -> Option<usize> {
            if old < prelude {
                return Some(old);
            }
            let i = ranges.partition_point(|&(_, end, _)| end <= old);
            let &(start, end, new) = ranges.get(i)?;
            (start..end).contains(&old).then_some(new + (old - start))
        }
    };
    let lazy = Arc::new(map.clone());
    let mut eager = map;
    let moved = loaded
        .delta
        .relocate_lazy_sealed(
            RelocationTarget { dependency_psi: elab.psi().clone(), dependencies: dependencies.clone(), map: &mut eager },
            lazy,
        )
        .map_err(|e| format!("it cannot be moved here: {e}"))?;
    lap(1);
    let replayed = if trust {
        // Vouched for, around this replay only: the gate is consulted by
        // image replay alone (`admits_replay`, `admits_statement`) and
        // never vouches for a declaration a check elaborates.
        elab.set_gate(Arc::new(Trusted));
        let replayed = elab.replay_module_delta_keyed(&moved, &dependencies, Some(&key.bytes()));
        elab.clear_gate();
        replayed
    } else {
        elab.replay_module_delta(&moved, &dependencies)
    };
    lap(2);
    replayed.map_err(|e| format!("its replay was refused: {e}"))?;
    Ok(loaded.interface_hash)
}

/// The gate a trusting replay runs under: it vouches for the image's replay
/// and its statements, and for nothing else.
struct Trusted;

impl KernelGate for Trusted {
    fn admits(&self, _psi: &GlobalCtx, _item: &GateItem<'_>) -> bool {
        false
    }

    fn accepted(&self, _psi: &GlobalCtx, _item: &GateItem<'_>, _unsealed: &[usize], _glued: &[usize]) {}

    fn admits_replay(&self, _key: &[u8; 32]) -> bool {
        true
    }

    fn admits_statement(&self, _psi: &GlobalCtx, _binding: &GlobalBinding) -> bool {
        true
    }
}
