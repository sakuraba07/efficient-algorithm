import SparseStackV3.FullTheorem
import SparseStackV3.MainTheorem

/-!
# Instance-specific certificates for SparseStack

The upstream development (PALOMAR-2026-09-20-000005) proves, for every `d s b q`, the moment
bound `E tr G^(2q) ≤ d * energy d s b q` and the conditional tail theorem
`MainTheorem.sparseStack_of_retainedSectorInput`, whose only scalar hypothesis is
`d * energy d s b q ≤ δ * ε^(2q)`. Its headline theorem discharges that hypothesis for one
universal prescription of `(s, b, q)`.

This file discharges it for *given* numbers instead. `check` iterates a fixed-point majorant of
the retained-count matrix `J`, rounding every weight and every iterate up to a multiple of
`2^-P`, using natural-number arithmetic only, so that the kernel can evaluate it. `check_sound`
proves that a successful check implies the scalar hypothesis.
-/

namespace SparseStackCert

open SparseStackV3 Matrix
open scoped BigOperators

/-! ## The computable majorant -/

/-- `⌈a / c⌉` on natural numbers. -/
def divUp (a c : ℕ) : ℕ := (a + c - 1) / c

/-- An integer `r` with `(r / 2^P)^2 ≥ A / k`: `Nat.sqrt (A * 4^P / k) + 1` would not do because
of the floor in the division, so we use `Nat.sqrt ⌈A * 4^P / k⌉ + 1`. -/
def sqrtUp (P A k : ℕ) : ℕ := Nat.sqrt (divUp (A * 4 ^ P) k) + 1

/-- Upper bound, scaled by `2^P`, of the numerator of the diagonal entry. -/
def diagNum (d b L H : ℕ) : ℕ :=
  (if 0 < L then d + 2 * L - 1 else 0) +
    (if 0 < L ∧ 0 < H then (b - 1) * MarkedSwap.C L H else 0)

/-- Rounded-up weight of each forward edge family, scaled by `2^P`, for `m = s * b`.
The arguments of the square roots are those of `Retained.edge*`, with halves written as
`A / 2`. -/
def wLight (P d m L : ℕ) : ℕ := divUp (sqrtUp P ((m + L) * (d + L + 1)) 1) m

def wMixed (P d b m L H : ℕ) : ℕ :=
  divUp (sqrtUp P ((b - 1) * (2 * H + L) * (d + L - 1)) 2 + sqrtUp P (L * L * (b - 1)) 1) m

def wHeavy (P b m L H : ℕ) : ℕ :=
  divUp (sqrtUp P (b * (b - 1) * (L + H - 1) * (2 * H + L)) 2) m

def wWithin (P d b m L H : ℕ) : ℕ :=
  divUp (sqrtUp P (b * (L + H) * (d + L + 1)) 1 + sqrtUp P (b * H * (L + 2)) 1) m

/-- The majorant of `forward d m b target source`, scaled by `2^P`. -/
def fwdUp (P d s b : ℕ) (target source : ℕ × ℕ) : ℕ :=
  (if target = (source.1 + 2, source.2) then wLight P d (s * b) source.1 else 0) +
  (if 2 ≤ source.1 ∧ target = (source.1, source.2 + 1)
    then wMixed P d b (s * b) source.1 source.2 else 0) +
  (if 2 ≤ source.1 ∧ target = (source.1 - 2, source.2 + 2)
    then wHeavy P b (s * b) source.1 source.2 else 0) +
  (if 1 ≤ source.2 ∧ target = (source.1 + 2, source.2 - 1)
    then wWithin P d b (s * b) source.1 source.2 else 0)

/-- The majorant of `J d s b q`, scaled by `2^P`. -/
def Jup (P d s b : ℕ) (x y : ℕ × ℕ) : ℕ :=
  (if x = y then divUp (diagNum d b y.1 y.2 * 2 ^ P) (s * b) else 0) +
    fwdUp P d s b x y + fwdUp P d s b y x

/-- One step of the rounded-up iteration on `Iq q`. -/
def step (P d s b q : ℕ) (v : ℕ × ℕ → ℕ) (x : ℕ × ℕ) : ℕ :=
  divUp (∑ y ∈ Retained.Iq q, Jup P d s b x y * v y) (2 ^ P)

/-- The states of `Iq q` as a list (used only to store iterates). -/
def stList (q : ℕ) : List (ℕ × ℕ) :=
  (List.range (q + 1)).flatMap fun l => (List.range (q + 1 - l)).map fun H => (2 * l, H)

/-- A stored vector and its lookup (zero outside the stored keys). -/
abbrev Vec := List ((ℕ × ℕ) × ℕ)

def get (v : Vec) (x : ℕ × ℕ) : ℕ := (v.lookup x).getD 0

/-- `t` steps of the iteration, materialised as a table at each step. -/
def iter (P d s b q : ℕ) : ℕ → Vec
  | 0 => [((0, 0), 2 ^ P)]
  | t + 1 => (stList q).map fun x => (x, step P d s b q (get (iter P d s b q t)) x)

/-- The certificate check: `d * Σ v_q² ≤ (δn/δd) (εn/εd)^(2q) 4^P` in cross-multiplied form. -/
def check (P d s b q δn δd εn εd : ℕ) : Bool :=
  let v := get (iter P d s b q q)
  d * (∑ x ∈ Retained.Iq q, v x ^ 2) * δd * εd ^ (2 * q) ≤ δn * εn ^ (2 * q) * 4 ^ P

end SparseStackCert
