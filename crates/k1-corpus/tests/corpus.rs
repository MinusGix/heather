use heather_elab_v2::Module;
use heather_k1::{CoIndDecl, CtorDecl, Decl, Env, Expr, IndBlock, IndDecl, Kind, Node, wire};
use heather_syntax_v2::{Item, format_ast, parse_file};

fn telescope(mut ty: &Expr) -> (Vec<Expr>, &Expr) {
    let mut domains = vec![];
    while let Node::Pi(a, b) = &**ty {
        domains.push(a.clone());
        ty = b;
    }
    (domains, ty)
}

// Invert the public K1 entry layout for one family per block.
fn family(env: &Env, id: u32, count: usize, co: bool) -> Decl {
    let entry = env.decl(id).unwrap();
    let univ_params = entry.univ_params;
    let (mut params, result) = telescope(&entry.ty);
    let Node::Sort(sort) = &**result else {
        panic!()
    };
    let sort = sort.clone();
    let end = id + 1 + count as u32;
    let members = (id + 1..end).map(|i| env.decl(i).unwrap());
    match &env.decl(end).unwrap().kind {
        Kind::Rec { params: n, .. } if !co => {
            let indices = params.split_off(*n);
            let ctors = members
                .map(|c| {
                    let Kind::Ctor { fields, .. } = &c.kind else {
                        panic!()
                    };
                    let (_, result) = telescope(&c.ty);
                    let result_indices = result.spine().1.split_off(*n);
                    CtorDecl {
                        fields: fields.clone(),
                        result_indices,
                    }
                })
                .collect();
            Decl::IndBlock(IndBlock {
                univ_params,
                params,
                members: vec![IndDecl {
                    indices,
                    sort,
                    ctors,
                }],
            })
        }
        Kind::Corec { params: n, .. } if co => {
            let indices = params.split_off(*n);
            let fields = members
                .map(|p| {
                    let Kind::Proj { shape, .. } = &p.kind else {
                        panic!()
                    };
                    shape.clone()
                })
                .collect();
            Decl::CoInd(CoIndDecl {
                univ_params,
                params,
                indices,
                sort,
                fields,
            })
        }
        _ => panic!("unexpected family layout"),
    }
}

// Env forgets opaque bodies. Recheck just this prefix with the last
// theorem transparent. Earlier theorems keep their original opacity.
fn proof(src: &str, root: usize, id: u32) -> Expr {
    let mut ast = parse_file(src);
    ast.roots.truncate(root + 1);
    let item = &mut ast.decls[ast.roots[root].0 as usize].kind.item;
    let Item::Theorem(h, t, b) = std::mem::replace(item, Item::Mutual(vec![])) else {
        panic!()
    };
    *item = Item::Fn(h, t, b);
    let mut prefix = Module::default();
    prefix.extend(&ast).unwrap();
    let Kind::Def(body) = &prefix.env().decl(id).unwrap().kind else {
        panic!()
    };
    body.clone()
}

fn check(src: &str, count: usize) -> (String, Vec<u8>) {
    let ast = parse_file(src);
    let mut m = Module::default();
    m.extend(&ast).unwrap_or_else(|e| {
        panic!(
            "line {} {:?}: {}",
            1 + src[..e.span.start as usize].matches('\n').count(),
            &src[e.span],
            e.message
        )
    });
    assert_eq!(ast.roots.len(), count);
    let env = m.env();
    let mut decls = vec![];
    for (i, &root) in ast.roots.iter().enumerate() {
        let id = |h: &heather_syntax_v2::Header| m.lookup(ast[h.name.kind]).unwrap();
        let item = &ast[root].kind.item;
        let decl = match item {
            Item::Inductive(h, _, cs) => family(env, id(h), cs.len(), false),
            Item::Coinductive(h, _, fs) => family(env, id(h), fs.len(), true),
            Item::Fn(h, ..) | Item::Theorem(h, ..) => {
                let entry = env.decl(id(h)).unwrap();
                let (body, reducible) = match (item, &entry.kind) {
                    (Item::Theorem(..), Kind::Opaque) => (proof(src, i, id(h)), false),
                    (Item::Fn(..), Kind::Def(b)) => (b.clone(), true),
                    _ => panic!("unexpected opacity at root {i}"),
                };
                Decl::Def {
                    univ_params: entry.univ_params,
                    ty: entry.ty.clone(),
                    body,
                    reducible,
                }
            }
            _ => panic!("unexpected declaration or axiom"),
        };
        decls.push(decl);
    }
    let bytes = wire::encode(&decls).unwrap();
    let replay = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), replay.len());
    for i in 0..env.len() as u32 {
        let original = env.decl(i).unwrap();
        let restored = replay.decl(i).unwrap();
        assert_eq!(original.ty, restored.ty, "signature {i}");
        assert_eq!(original.univ_params, restored.univ_params);
        assert_eq!(
            std::mem::discriminant(&original.kind),
            std::mem::discriminant(&restored.kind)
        );
    }
    (format_ast(&ast), bytes)
}

macro_rules! corpus {
    ($name:ident,$count:literal) => {
        #[test]
        fn $name() {
            let src = include_str!(concat!("../corpus/", stringify!($name), ".hthr"));
            let (fmt, bytes) = check(src, $count);
            let (again, formatted_bytes) = check(&fmt, $count);
            assert_eq!(again, fmt);
            assert!(
                bytes == formatted_bytes,
                "formatting changed K1 declarations"
            );
        }
    };
}
corpus!(nat_arith, 23);
corpus!(list_option, 19);
corpus!(vec_indexed, 22);
corpus!(c0_mini, 16);
corpus!(codata_itree, 17);
corpus!(instances, 31);

#[test]
fn rejects_out_of_bounds() {
    let mut module =
        heather_elab_v2::elaborate(include_str!("../corpus/vec_indexed.hthr")).unwrap();
    let bad = parse_file("fn past_end -> Nat { nth(two, Next(2, Next(1, First(0)))) }");
    assert!(bad.errors.is_empty());
    let err = module.extend(&bad).unwrap_err();
    assert!(err.message.contains("mismatch"), "{err:?}");
    assert!(module.lookup("past_end").is_none());
}
