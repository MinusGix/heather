//! Shared plan decoding for the two bytes-level certificate writers.

/// One routine's optimizer plan (`RoutinePlan`), kept structured so staged
/// certificates can hoist its `live` view table and chain its `leaves`
/// suffixes instead of repeating `({plan}).leaves.drop(pos)` or writing one
/// flat list literal.
#[derive(Clone)]
pub(crate) struct RoutinePlanLit {
    pub live: String,
    pub leaves: Vec<String>,
}

impl RoutinePlanLit {
    pub(crate) fn literal(&self) -> String {
        format!("RoutinePlan({}, [{}])", self.live, self.leaves.join(", "))
    }
}

pub(crate) fn format_plans(plans: &[RoutinePlanLit]) -> String {
    plans.iter().map(RoutinePlanLit::literal).collect::<Vec<_>>().join(", ")
}

/// The probe's optimizer plan (`bytes_level_pipeline::plans_numbers`)
/// as structured per-routine literals for the certificate.
pub(crate) fn plans_literal(codes: &[u64]) -> Result<Vec<RoutinePlanLit>, String> {
    fn instance(next: &mut impl FnMut() -> Result<u64, String>) -> Result<String, String> {
        let k = next()?;
        let n = next()?;
        let args = (0..n).map(|_| next().map(|a| a.to_string())).collect::<Result<Vec<_>, String>>()?;
        Ok(format!("{k}, [{}]", args.join(", ")))
    }

    fn inferences(next: &mut impl FnMut() -> Result<u64, String>) -> Result<String, String> {
        let mut steps = Vec::new();
        for _ in 0..next()? {
            steps.push(format!("bytes_level_replay::Inference({})", instance(next)?));
        }
        Ok(format!("[{}]", steps.join(", ")))
    }
    let bad = || format!("the optimizer's plan does not read back at {codes:?}");
    let mut it = codes.iter().copied();
    let mut next = || it.next().ok_or_else(bad);
    let mut plans = Vec::new();
    let mut first = next();
    while let Ok(live) = first {
        let live = match live {
            0 => "Live::All".to_string(),
            1 => {
                let n = next()?;
                let views = (0..n).map(|_| Ok(format!("bytes_level_agree::View({}, {})", next()?, next()?))).collect::<Result<Vec<_>, String>>()?;
                format!("Live::Only([{}])", views.join(", "))
            }
            2 => {
                enum Vt { Empty, Node(Vec<u64>, Box<Vt>, Box<Vt>) }
                fn put(t: &mut Vt, id: u64, w: u64) {
                    if let Vt::Empty = t {
                        *t = Vt::Node(Vec::new(), Box::new(Vt::Empty), Box::new(Vt::Empty));
                    }
                    let Vt::Node(widths, odd, even) = t else { unreachable!() };
                    if id == 0 {
                        widths.insert(0, w);
                    } else {
                        let k = id - 1;
                        if k & 1 == 0 { put(odd, k >> 1, w); } else { put(even, k >> 1, w); }
                    }
                }
                fn fmt_vt(t: &Vt) -> String {
                    match t {
                        Vt::Empty => "ViewTable::Empty".to_string(),
                        Vt::Node(ws, odd, even) => format!(
                            "ViewTable::Node([{}], {}, {})",
                            ws.iter().map(u64::to_string).collect::<Vec<_>>().join(", "),
                            fmt_vt(odd),
                            fmt_vt(even),
                        ),
                    }
                }
                let n = next()?;
                let mut pairs = Vec::with_capacity(n as usize);
                for _ in 0..n { pairs.push((next()?, next()?)); }
                let mut vt = Vt::Empty;
                for &(w, id) in pairs.iter().rev() { put(&mut vt, id, w); }
                format!("Live::Table({})", fmt_vt(&vt))
            }
            _ => return Err(bad()),
        };
        let leaves = next()?;
        let mut ls = Vec::new();
        for _ in 0..leaves {
            let edits = next()?;
            let mut es = Vec::new();
            for _ in 0..edits {
                es.push(match next()? {
                    0 => "Edit::Keep".to_string(),
                    1 => "Edit::Drop".to_string(),
                    2 => format!("Edit::Rule({})", instance(&mut next)?),
                    3 => format!("Edit::Forward({})", next()?),
                    4 => "Edit::DropStore".to_string(),
                    5 => "Edit::Fold".to_string(),
                    6 => "Edit::Prune".to_string(),
                    7 => format!("Edit::Reuse({})", next()?),
                    8 => {
                        let rewrite = instance(&mut next)?;
                        format!("Edit::Using({}, {rewrite})", inferences(&mut next)?)
                    }
                    9 => {
                        let bit = match next()? { 0 => "False", 1 => "True", _ => return Err(bad()) };
                        format!("Edit::PruneBy(bytes_level_replay::Decision({bit}, {}))", inferences(&mut next)?)
                    }
                    _ => return Err(bad()),
                });
            }
            ls.push(format!("[{}]", es.join(", ")));
        }
        plans.push(RoutinePlanLit { live, leaves: ls });
        first = next();
    }
    Ok(plans)
}
