//! Output-sensitive multiplication of sparse multivariate polynomials over a word-size prime field.
//!
//! See `research/04-sparse-polynomial-multiplication.md` for the background and measurements.
pub mod classical;
pub mod field;
pub mod int;
pub mod mul;
pub mod ntt;
pub mod par;
pub mod poly;
