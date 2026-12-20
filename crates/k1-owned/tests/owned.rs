#![forbid(unsafe_code)]
use heather_k1_codegen::{Error, Value};
use heather_k1_owned::Index;
use heather_k1_owned::{Expr::*, Param::*, Stmt::*, *};
use std::{fmt::Write, fs, process::Command};
fn copy() -> OwnedIr {
    let i = Index::Argument(2);
    OwnedIr {
        symbol: "owned_copy".into(),
        params: vec![Exclusive, Shared, Word],
        proofs: vec![
            Premise::Bound { slice: 0, index: 2 },
            Premise::Bound { slice: 1, index: 2 },
        ],
        body: vec![Write(
            0,
            i,
            Some(Witness::Proof(0)),
            Read(1, i, Some(Witness::Proof(1))),
        )],
        result: Len(0),
    }
}
#[test]
fn loans() {
    let a = (4, Exclusive);
    for b in [Exclusive, Shared] {
        assert!(
            check_call(&[Exclusive, b], &[a, a])
                .unwrap_err()
                .contains("conflicting")
        );
        assert!(check_call(&[b, Exclusive], &[a, a]).is_err());
    }
    check_call(&[Shared, Shared], &[a, a]).unwrap();
    check_call(&[Exclusive, Shared], &[a, (5, Shared)]).unwrap();
    assert!(check_call(&[Exclusive], &[(1, Shared)]).is_err());
}
#[test]
fn moves() {
    let mut ir = copy();
    ir.body.push(Move(0, 3));
    assert!(ir.emit().unwrap_err().contains("use after move"));
    ir.result = Len(3);
    ir.emit().unwrap();
    ir.body.push(For(3, vec![Move(3, 4)]));
    assert!(ir.emit().unwrap_err().contains("invariant"));
}
#[test]
fn bounds() {
    let mut ir = copy();
    assert_eq!(ir.emit().unwrap().header.matches("size_t").count(), 2);
    ir.params[0] = Shared;
    assert!(ir.emit().unwrap_err().contains("write through shared"));
    for w in [None, Some(Witness::Proof(1)), Some(Witness::LoopBound)] {
        let mut ir = copy();
        ir.result = Read(0, Index::Argument(2), w);
        assert!(ir.emit().unwrap_err().contains("bounds witness"));
    }
    let mut ir = copy();
    ir.body = vec![For(
        0,
        vec![Set(Read(1, Index::Loop, Some(Witness::LoopBound)))],
    )];
    assert!(ir.emit().is_err());
    ir.body = vec![Write(0, Index::Argument(2), None, Lit(0))];
    assert!(ir.emit().is_err());
}
fn gcc() -> bool {
    cfg!(all(target_os = "linux", target_arch = "x86_64"))
        && Command::new("gcc").arg("--version").output().is_ok()
}
#[test]
fn replay_without_compiler() {
    for k in ALL {
        let p = k.literal(&[2, 0, 0, 3], 0).unwrap();
        let expected = match k {
            Kernel::Sum => 5,
            Kernel::CountZero => 2,
            Kernel::FindZero => 1,
        };
        assert!(matches!(p.run(100000),Ok(Value::Nat(n)) if n==expected));
    }
}
#[test]
fn binding() {
    if !gcc() {
        return;
    }
    let (_, mut cert) = Kernel::Sum.compile().unwrap();
    cert.verify().unwrap();
    cert.object[0] ^= 1;
    assert!(cert.verify().is_err());
    cert.object[0] ^= 1;
    cert.declaration_wire[0] ^= 1;
    assert!(cert.verify().is_err());
    cert.declaration_wire[0] ^= 1;
    cert.erased.clear();
    assert!(cert.verify().is_err());
}
#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn native() {
    if !gcc() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("k1-owned-test-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut main = String::from("#include \"api.h\"\nint main(int argc,char **argv){(void)argv;\n");
    let mut header = String::new();
    let mut objects = vec![];
    for k in ALL {
        let (module, cert) = k.compile().unwrap();
        header.push_str(&module.header);
        let file = format!("{}.o", k.name());
        fs::write(dir.join(&file), cert.object).unwrap();
        objects.push(file);
        for xs in [
            &[][..],
            &[0],
            &[1],
            &[5, 4, 0, 1, 0],
            &[0, 3, 2],
            &[7, 8, 4],
            &[u64::MAX, 0],
            &[1 << 63],
        ] {
            let big = xs.iter().any(|x| *x > 100);
            if big && k == Kernel::Sum {
                continue;
            }
            for seed in if k == Kernel::Sum {
                &[0, u64::MAX - 20][..]
            } else {
                &[0]
            } {
                let expected = if big {
                    u64::try_from(k.reduce(xs, *seed).unwrap()).unwrap()
                } else {
                    let p = k.literal(xs, *seed).unwrap();
                    let v = p.run(1000000).unwrap();
                    let Value::Nat(y) = &v else { panic!() };
                    *y
                };
                let words = xs
                    .iter()
                    .map(|x| format!("UINT64_C({x})"))
                    .collect::<Vec<_>>()
                    .join(",");
                let ptr = if xs.is_empty() {
                    "NULL".into()
                } else {
                    format!("(uint64_t[]){{{words}}}")
                };
                let extra = if k == Kernel::Sum {
                    format!(",UINT64_C({seed})")
                } else {
                    String::new()
                };
                writeln!(
                    main,
                    "if ({}({ptr},{}{extra}) != UINT64_C({expected})) return 1;",
                    cert.symbol,
                    xs.len()
                )
                .unwrap();
            }
        }
    }
    let p = Kernel::Sum.literal(&[0], u64::MAX).unwrap();
    assert!(matches!(p.run(100000), Ok(Value::Nat(u64::MAX))));
    main.push_str("if(owned_sum((uint64_t[]){0},1,UINT64_MAX)!=UINT64_MAX)return 1;\n");
    let p = Kernel::Sum.literal(&[4], u64::MAX).unwrap();
    assert!(matches!(p.run(100000), Err(Error::Overflow)));
    let wide = Kernel::Sum.reduce(&[1], u64::MAX).unwrap();
    assert_eq!(wide, 1u128 << 64);
    writeln!(main, "const uint64_t wrapped=UINT64_C({});", wide as u64).unwrap();
    let mut wrap = copy();
    wrap.symbol = "owned_wrap".into();
    wrap.result = Add(Box::new(Arg(2)), Box::new(Lit(u64::MAX)));
    let mut extra = String::new();
    // Two independent reverse loops implement sum(xs, sum(ys, seed)).
    let pair = OwnedIr {
        symbol: "owned_pair".into(),
        params: vec![Shared, Shared, Word],
        proofs: vec![],
        body: vec![
            Set(Arg(2)),
            Reverse(
                1,
                vec![CheckedAdd(Read(1, Index::Loop, Some(Witness::LoopBound)))],
            ),
            Reverse(
                0,
                vec![CheckedAdd(Read(0, Index::Loop, Some(Witness::LoopBound)))],
            ),
        ],
        result: Acc,
    };
    let sum = |xs: &[u64], seed| {
        let p = Kernel::Sum.literal(xs, seed).unwrap();
        let y = p.run(1000000).unwrap();
        let Value::Nat(n) = &y else { panic!() };
        *n
    };
    let seed = u64::MAX - 40;
    let expected = sum(&[9, 2, 8], sum(&[4, 6], seed));
    writeln!(main,"if(owned_pair((uint64_t[]){{9,2,8}},3,(uint64_t[]){{4,6}},2,UINT64_C({seed}))!=UINT64_C({expected})) return 5;").unwrap();
    for ir in [copy(), wrap, pair] {
        let m = ir.emit().unwrap();
        header.push_str(&m.header);
        extra.push_str(&m.implementation)
    }
    main.push_str(
        "uint64_t a[]={9,2,8}, b[]={4,UINT64_MAX,6};
 if(argc>2){owned_sum(b,SIZE_MAX,0);return 4;} if(argc>1){owned_sum(b,1,UINT64_MAX);return 3;}
 if(owned_copy(a,3,b,3,1)!=3 || a[0]!=9 || a[1]!=UINT64_MAX || a[2]!=8) return 2;
 return owned_wrap(a,3,b,3,1)!=wrapped;}",
    );
    fs::write(dir.join("api.h"), header).unwrap();
    fs::write(dir.join("extra.c"), extra).unwrap();
    fs::write(dir.join("main.c"), main).unwrap();
    assert!(
        Command::new("gcc")
            .current_dir(&dir)
            .args(FLAGS)
            .args(["extra.c", "main.c", "-o", "test"])
            .args(objects)
            .status()
            .unwrap()
            .success()
    );
    let run = || Command::new(dir.join("test"));
    assert!(run().status().unwrap().success());
    use std::os::unix::process::ExitStatusExt;
    for args in [vec!["overflow"], vec!["bad", "extent"]] {
        assert_eq!(
            run()
                .args(args)
                .current_dir(&dir)
                .status()
                .unwrap()
                .signal(),
            Some(4)
        );
    }
    fs::remove_dir_all(dir).unwrap();
}
