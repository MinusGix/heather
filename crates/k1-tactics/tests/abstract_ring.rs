//! Check proof terms in an entirely open telescope, including all operations
//! and laws. No declarations are added to the empty kernel environment.
use heather_k1_tactics::{AlgebraLemmas, GroupLemmas, ProductLemmas, Simp};
use k1::{Draft, Error, Expr, LevelExpr, Node::*};

fn v(i: usize) -> Expr {
    Var(i as u32).expr()
}

#[test]
fn open_ring() {
    let mut ctx = vec![Sort(LevelExpr::zero()).expr()];
    // R, add, zero, neg, sub, mul, one, a, b, c
    for arity in [2, 0, 1, 2, 2, 0, 0, 0, 0] {
        let t = ctx.len() - 1;
        ctx.push(
            (0..arity)
                .rev()
                .fold(v(t + arity), |body, i| Pi(v(t + i), body).expr()),
        );
    }
    // Use levels to refer to the operations across successive binders.
    for (i, arity) in [3, 2, 1, 1, 2, 2, 1, 3, 2, 1, 1, 3, 2]
        .into_iter()
        .enumerate()
    {
        let t = ctx.len() - 1;
        let local = |k| v(t + arity - k);
        let add = |a, b| local(1).apps([a, b]);
        let neg = |a| local(3).app(a);
        let mul = |a, b| local(5).apps([a, b]);
        let x = || v(arity - 1);
        let y = || v(arity - 2);
        let z = || v(0);
        let (lhs, rhs) = match i {
            0 => (add(add(x(), y()), z()), add(x(), add(y(), z()))),
            1 => (add(x(), y()), add(y(), x())),
            2 => (add(x(), local(2)), x()),
            3 => (add(x(), neg(x())), local(2)),
            4 => (local(4).apps([x(), y()]), add(x(), neg(y()))),
            5 => (neg(add(x(), y())), add(neg(x()), neg(y()))),
            6 => (neg(neg(x())), x()),
            7 => (mul(mul(x(), y()), z()), mul(x(), mul(y(), z()))),
            8 => (mul(x(), y()), mul(y(), x())),
            9 => (mul(x(), local(6)), x()),
            10 => (mul(x(), local(2)), local(2)),
            11 => (mul(x(), add(y(), z())), add(mul(x(), y()), mul(x(), z()))),
            _ => (mul(x(), neg(y())), neg(mul(x(), y()))),
        };
        let eq = Id(local(0), lhs, rhs).expr();
        ctx.push(
            (0..arity)
                .rev()
                .fold(eq, |body, j| Pi(v(t + j), body).expr()),
        );
    }
    let local = |k| v(ctx.len() - 1 - k);
    let laws = AlgebraLemmas {
        add: local(1),
        zero: local(2),
        add_assoc: local(10),
        add_comm: local(11),
        add_zero: local(12),
        group: Some(GroupLemmas {
            neg: local(3),
            sub: local(4),
            add_neg: local(13),
            sub_eq_add_neg: local(14),
            neg_add: local(15),
            neg_neg: local(16),
        }),
        product: Some(ProductLemmas {
            mul: local(5),
            one: local(6),
            mul_assoc: local(17),
            mul_comm: local(18),
            mul_one: local(19),
            mul_zero: local(20),
            left_distrib: local(21),
            mul_neg: Some(local(22)),
        }),
    };
    let env = Draft::default();
    let simp = Simp::in_context(&env, 0, &ctx);
    let add = |a, b| local(1).apps([a, b]);
    let neg = |a| local(3).app(a);
    let sub = |a, b| local(4).apps([a, b]);
    let mul = |a, b| local(5).apps([a, b]);
    let eq = |a, b| Id(local(0), a, b).expr();
    let (x, y, z) = (|| local(7), || local(8), || local(9));
    for goal in [
        eq(sub(add(x(), y()), add(y(), x())), local(2)),
        eq(neg(sub(x(), y())), sub(y(), x())),
        eq(neg(local(2)), local(2)),
        eq(sub(add(z(), sub(y(), x())), sub(z(), x())), y()),
    ] {
        simp.abel(&goal, &laws).unwrap();
    }
    for goal in [
        eq(
            mul(add(x(), y()), sub(x(), y())),
            sub(mul(x(), x()), mul(y(), y())),
        ),
        eq(mul(neg(x()), neg(y())), mul(y(), x())),
        eq(mul(mul(y(), z()), x()), mul(z(), mul(x(), y()))),
        eq(sub(mul(z(), local(6)), mul(local(2), x())), z()),
    ] {
        simp.ring(&goal, &laws).unwrap();
    }
    assert_eq!(
        simp.abel(&eq(sub(x(), y()), y()), &laws),
        Err(Error::Mismatch)
    );
    assert_eq!(
        simp.ring(&eq(mul(x(), x()), x()), &laws),
        Err(Error::Mismatch)
    );
}
