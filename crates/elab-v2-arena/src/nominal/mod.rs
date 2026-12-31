//! Small indexed inductives and nominal records with primitive projections.
use super::*;
use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};

mod family;
mod matrix;
mod index;
mod lower;

pub use family::parents;
pub(crate) use family::{
    Argument, Family, Member, Rest, Shape, Split, Standing, Telescope, called_fields,
    hidden_fields, is_class, is_linear, is_prop, prop_fields,
};
use family::*;
