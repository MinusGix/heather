#![forbid(unsafe_code)]
use heather_k1_owned::{Kernel::*, Param::*, *};
use std::{fmt::Write, fs, process::Command};

#[test]
fn contracts() {
    let mut ir = AxpyInplace.ir();
    assert!(check_call(&ir.params, &[(0, Word), (1, Shared), (1, Exclusive)]).is_err());
    check_call(&ir.params, &[(0, Word), (1, Shared), (2, Exclusive)]).unwrap();
    ir.body.insert(0, Stmt::Move(2, 3));
    assert!(ir.emit().unwrap_err().contains("use after move"));
    for k in [DotProduct, MemcmpU64, AxpyInplace] {
        let mut ir = k.ir();
        ir.proofs.clear();
        assert!(ir.emit().unwrap_err().contains("bounds witness"));
        ir.proofs.push(Premise::SameLength(1, 1));
        assert!(ir.emit().unwrap_err().contains("bounds witness"));
    }
    assert!(DotProduct.reduce_pair(&[1], &[]).is_err());
    assert!(AxpyInplace.transform_words(&[], 2, &[1]).is_err());
}

#[test]
#[ignore = "needs GCC 14.2.0; goes with the C path"]
fn differential() {
    let mut code = String::from(
        "int main(int argc, char **argv){
        (void)argv;
        uint64_t one=1;
        if(argc==2) return (int)owned_dot_product(&one,1,NULL,0);
        if(argc==3) return (int)owned_memcmp_u64(&one,1,NULL,0);
        if(argc==4) return (int)owned_axpy_inplace(3,&one,1,NULL,0);",
    );
    assert_eq!(
        ClampInplace.transform_words(&[0, 2, 4], 3, &[1]).unwrap(),
        [1, 1, 1]
    );
    code.push_str("\nif(owned_clamp_inplace(&one,1,3,1)!=1 || one!=1) return 4;\n");
    let words = |xs: &[u64]| {
        xs.iter()
            .map(|x| format!("UINT64_C({x}),"))
            .collect::<String>()
    };
    let max = u64::MAX;
    for (xs, ys) in [
        (&[][..], &[][..]),
        (&[1], &[1]),
        (&[2], &[3]),
        (&[1, 2, 3], &[1, 2, 3]),
        (&[0, 2, 3], &[1, 2, 4]),
        (&[1, 2, 3], &[1, 2, 4]),
        (&[max, 1], &[1, 1]),
    ] {
        let n = xs.len();
        let dot = DotProduct.reduce_pair(xs, ys).unwrap();
        let cmp = MemcmpU64.reduce_pair(xs, ys).unwrap();
        assert_eq!(
            dot,
            xs.iter()
                .zip(ys)
                .fold(0u64, |s, (x, y)| s.wrapping_add(x.wrapping_mul(*y)))
        );
        assert_eq!(
            cmp as usize,
            xs.iter().zip(ys).position(|(x, y)| x != y).unwrap_or(n)
        );
        let axpy = AxpyInplace.transform_words(xs, 2, ys).unwrap();
        let clamp = ClampInplace.transform_words(xs, 1, &[2]).unwrap();
        writeln!(
            code,
            "{{uint64_t x[]={{ {}42}}, y[]={{ {}43}}, z[]={{ {}42}};
            if(owned_dot_product(x,{n},y,{n})!=UINT64_C({dot}) ||
               owned_memcmp_u64(x,{n},y,{n})!={cmp} ||
               owned_axpy_inplace(2,y,{n},x,{n})!={n} ||
               owned_clamp_inplace(z,{n},1,2)!={n} ||
               x[{n}]!=42 || z[{n}]!=42 || y[{n}]!=43) return 1;",
            words(xs),
            words(ys),
            words(xs)
        )
        .unwrap();
        for i in 0..n {
            assert_eq!(axpy[i], xs[i].wrapping_add(2 * ys[i]));
            assert_eq!(clamp[i], xs[i].clamp(1, 2));
            writeln!(code, "if(x[{i}]!=UINT64_C({}) || z[{i}]!=UINT64_C({}) || y[{i}]!=UINT64_C({})) return 2;",
                axpy[i], clamp[i], ys[i]).unwrap();
        }
        code.push('}');
    }
    // Products too large for practical unary reference reduction.
    code.push_str(
        "{uint64_t a=UINT64_MAX,b=2;
        if(owned_dot_product(&a,1,&b,1)!=UINT64_MAX-1 ||
           owned_axpy_inplace(UINT64_MAX,&b,1,&a,1)!=1 || a!=UINT64_MAX-2) return 3;}",
    );
    let dir = std::env::temp_dir().join(format!("phase3-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut gcc = Command::new("gcc");
    gcc.current_dir(&dir).args(FLAGS).arg("main.c");
    let mut headers = String::new();
    for k in [DotProduct, AxpyInplace, MemcmpU64, ClampInplace] {
        let (m, cert) = k.compile().unwrap();
        headers.push_str(&m.header);
        fs::write(dir.join(k.name()), cert.object).unwrap();
        gcc.arg(k.name());
    }
    fs::write(dir.join("main.c"), format!("{headers}{code}return 0;}}")).unwrap();
    assert!(gcc.status().unwrap().success());
    assert!(Command::new(dir.join("a.out")).status().unwrap().success());
    // A zero-length second span is valid by itself. Each pair must trap
    // before any indexed access, even for a foreign caller.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    for count in 1..=3 {
        use std::os::unix::process::ExitStatusExt;
        let status = Command::new(dir.join("a.out"))
            .current_dir(&dir)
            .args(&["extra"; 3][..count])
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(4));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "needs GCC 14.2.0; goes with the C path"]
fn tamper() {
    let (m, mut cert) = AxpyInplace.compile().unwrap();
    let mut c = m.implementation.into_bytes();
    let mut o = cert.object.clone();
    verify_cert(&cert, &c, &o).unwrap();
    c[0] ^= 1;
    assert!(verify_cert(&cert, &c, &o).is_err());
    c[0] ^= 1;
    *o.last_mut().unwrap() ^= 1;
    assert!(verify_cert(&cert, &c, &o).is_err());
    cert.params.swap(0, 1);
    assert!(cert.verify().is_err());
    cert.params.swap(0, 1);
    cert.undefined_symbols.push(1);
    assert!(cert.verify().is_err());
    cert.undefined_symbols.clear();
    cert.object_sha256.push('0');
    assert!(cert.verify().is_err());
    cert.object_sha256.pop();
    cert.declaration_hash.push('0');
    assert!(cert.verify().is_err());
    cert.declaration_hash.pop();
    cert.c_sha256.clear();
    assert!(cert.verify().is_err());
}
