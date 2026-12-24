#![forbid(unsafe_code)]
use heather_k1::{Decl, Node, wire};
use heather_k1_owned::{ALL, Kernel::*};
use std::{fs, process::Command};

#[test]
#[ignore = "needs GCC 14.2.0; goes with the C path"]
fn checked_statements_and_negative_replay() {
    for k in ALL {
        let (_, cert) = k.compile().unwrap();
        assert!(cert.undefined_symbols.is_empty());
        assert!(cert.theorem.is_some());
        let mut decls = wire::decode(&cert.declaration_wire).unwrap();
        assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
        let env = wire::replay(&cert.declaration_wire, wire::Limits::default()).unwrap();
        if let Some(id) = cert.theorem {
            assert_eq!(id + 1, env.len());
            let Decl::Def { body, .. } = decls.last_mut().unwrap() else {
                panic!()
            };
            *body = Node::Zero.expr();
            let corrupt = wire::encode(&decls).unwrap();
            assert!(wire::replay(&corrupt, wire::Limits::default()).is_err());
        }
    }
}

#[test]
#[ignore = "needs GCC 14.2.0; goes with the C path"]
fn new_exports_link_and_preserve_guards() {
    let dir = std::env::temp_dir().join(format!("hy-caller-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut main = String::new();
    let mut gcc = Command::new("gcc");
    gcc.current_dir(&dir)
        .args(["-std=c99", "-O2", "-Wall", "-Werror", "caller.c"]);
    for k in [
        ZeroU64,
        SquareInplace,
        ScaleInplace,
        FloorInplace,
        CapInplace,
    ] {
        let (module, cert) = k.compile().unwrap();
        main.push_str(&module.header);
        let file = format!("{}.o", k.name());
        fs::write(dir.join(&file), cert.object).unwrap();
        gcc.arg(file);
        let actual = k.transform_words(&[0, 2, 5], 3, &[]).unwrap();
        let expected = match k {
            ZeroU64 => [0, 0, 0],
            SquareInplace => [0, 4, 25],
            ScaleInplace => [0, 6, 15],
            FloorInplace => [3, 3, 5],
            CapInplace => [0, 2, 3],
            _ => unreachable!(),
        };
        assert_eq!(actual, expected);
    }
    main.push_str(
        r#"
#define RUN(call,a,b,c,d) do { uint64_t x[]={11,0,2,5,UINT64_MAX,12}; \
 if ((call)!=4 || x[0]!=11 || x[1]!=(a) || x[2]!=(b) || x[3]!=(c) || \
 x[4]!=(d) || x[5]!=12) return __LINE__; } while(0)
int main(void) {
    if (owned_zero_u64(NULL,0) || owned_square_inplace(NULL,0) ||
        owned_scale_inplace(NULL,0,3) || owned_floor_inplace(NULL,0,3) ||
        owned_cap_inplace(NULL,0,3)) return 1;
    RUN(owned_zero_u64(x+1,4),0,0,0,0);
    RUN(owned_square_inplace(x+1,4),0,4,25,1);
    RUN(owned_scale_inplace(x+1,4,3),0,6,15,UINT64_MAX-2);
    RUN(owned_floor_inplace(x+1,4,3),3,3,5,UINT64_MAX);
    RUN(owned_cap_inplace(x+1,4,3),0,2,3,3);
    return 0;
}"#,
    );
    fs::write(dir.join("caller.c"), main).unwrap();
    assert!(gcc.status().unwrap().success());
    assert!(Command::new(dir.join("a.out")).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
}
