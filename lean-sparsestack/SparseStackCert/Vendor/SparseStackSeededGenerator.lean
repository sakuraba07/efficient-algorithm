/-
Vendored from DiarHaidary/Nelson-Nguyen-conjecture-upper-bound-palomar
@ 3fdbf2cbb26c10c18bc799fa63fbd3a768f6f0e2 (`SparseFockFormal/SparseStackSeededGenerator.lean`, MIT,
Copyright (c) 2026 Diar Heidary). Changes: import paths; the final section
`SparseStackEndpoints` (which uses the Version 2 endgame) is omitted.
-/
import SparseStackCert.Vendor.SparseStackLimitedIndependence
import SparseStackCert.Vendor.UniformExactSFiniteLaw
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# A finite-field limited-independence generator for SparseStack

This module constructs the standard polynomial-evaluation generator rather
than postulating limited independence.  A seed is a polynomial of degree
strictly less than `k` over a finite field.  Distinct sites are assigned
distinct field points and the polynomial is evaluated there.  The general
construction uses a balanced decomposition `F ≃ A × R` and retains the first
coordinate, so it applies when the field is larger than the output alphabet;
the direct equivalence `F ≃ A` is recorded only as the residual-singleton
special case.

Lagrange interpolation proves that evaluations on every `k` sites form a
bijection.  Uniform seeds are therefore exactly uniform on those sites; all
smaller marginals follow by enlarging a site set to cardinality `k`.  The
result is an explicit `MatchesUpTo` certificate which plugs into the
limited-independence SparseStack theorem.

The binary Galois-field specialization takes `|F| = 2^u`, a selector alphabet
of size `2^v`, and a residual fiber of size `2^(u-v)`.  Thus its hypotheses
are exactly `sn ≤ 2^u` and `v ≤ u`, i.e. field size at least the number of
sites and divisibility by the selector alphabet size.  It proves an exact
seed-space cardinality `2^(u*k)`.  The construction is noncomputable in its
choice of finite equivalences and does not claim a bit-level implementation
of finite-field arithmetic.
-/

open scoped BigOperators Polynomial Matrix.Norms.L2Operator

namespace SparseFock

namespace SparseStackSeededGenerator

open SparseStackModel SparseStackDistribution
open FiniteLocalMoments

noncomputable section

variable {ι A F : Type*}

/-- Restriction of a coordinate vector to a finset of sites. -/
def restrictTo [DecidableEq ι] (T : Finset ι) (x : ι → A) : T → A :=
  fun i => x i

/-- Extend values on `T` by an arbitrary fixed default outside `T`. -/
def extendFrom [DecidableEq ι] [Nonempty A]
    (T : Finset ι) (y : T → A) : ι → A :=
  fun i => if hi : i ∈ T then y ⟨i, hi⟩ else Classical.choice inferInstance

@[simp] theorem extendFrom_apply_mem [DecidableEq ι] [Nonempty A]
    (T : Finset ι) (y : T → A) (i : T) :
    extendFrom T y i = y i := by
  simp [extendFrom, i.property]

/-- Uniform expectation on a product, for an observable of the first
coordinate only. -/
theorem uniform_prod_expect_fst
    [Fintype A] [Fintype F] [Nonempty A] [Nonempty F]
    (g : A → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (A × F)).expect (fun x => g x.1) =
      (FiniteLaw.uniform : FiniteLaw A).expect g := by
  classical
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hF : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [FiniteLaw.expect, FiniteLaw.uniform_weight]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Nat.cast_mul]
  calc
    (∑ a, ∑ _f : F, (1 / ((Fintype.card A : ℝ) * Fintype.card F)) * g a) =
        ∑ a, (1 / (Fintype.card A : ℝ)) * g a := by
      apply Finset.sum_congr rfl
      intro a _ha
      simp [hA, hF]
      field_simp
    _ = ∑ a, (1 / (Fintype.card A : ℝ)) * g a := rfl

/-- The uniform law on a finite product type is carried to the uniform law
on any equivalent type. -/
theorem uniform_expect_through_equiv
    {B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (g : B → ℝ) :
    (FiniteLaw.uniform : FiniteLaw A).expect (fun x => g (e x)) =
      (FiniteLaw.uniform : FiniteLaw B).expect g := by
  classical
  calc
    (FiniteLaw.uniform : FiniteLaw A).expect (fun x => g (e x)) =
        (FiniteLaw.map (FiniteLaw.uniform : FiniteLaw A) e).expect g := by
      symm
      exact FiniteLaw.map_expect _ _ _
    _ = (FiniteLaw.uniform : FiniteLaw B).expect g := by
      rw [FiniteLaw.map_uniform_equiv e]

/-- Split a full coordinate function into its coordinates on `T` and on the
complement. -/
def splitEquiv [DecidableEq ι] (T : Finset ι) :
    (ι → A) ≃ ((T → A) × ({i : ι // i ∉ T} → A)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ => A)

@[simp] theorem splitEquiv_fst [DecidableEq ι] (T : Finset ι)
    (x : ι → A) : (splitEquiv T x).1 = restrictTo T x := rfl

/-- Under the uniform full-function law, an arbitrary observable which
depends only on `T` has the uniform expectation over assignments on `T`. -/
theorem uniform_full_expect_of_dependsOn
    [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (T : Finset ι) (f : (ι → A) → ℝ) (hf : DependsOn T f) :
    (FiniteLaw.uniform : FiniteLaw (ι → A)).expect f =
      (FiniteLaw.uniform : FiniteLaw (T → A)).expect
        (fun y => f (extendFrom T y)) := by
  classical
  let g : (T → A) → ℝ := fun y => f (extendFrom T y)
  have hfactor (x : ι → A) : f x = g (restrictTo T x) := by
    apply hf x (extendFrom T (restrictTo T x))
    intro i hi
    simp [extendFrom, restrictTo, hi]
  calc
    (FiniteLaw.uniform : FiniteLaw (ι → A)).expect f =
        (FiniteLaw.uniform : FiniteLaw (ι → A)).expect
          (fun x => g ((splitEquiv T x).1)) := by
      apply FiniteLaw.expect_congr
      intro x
      simpa using hfactor x
    _ = (FiniteLaw.uniform :
          FiniteLaw ((T → A) × ({i : ι // i ∉ T} → A))).expect
          (fun x => g x.1) :=
      uniform_expect_through_equiv (splitEquiv T) (fun x => g x.1)
    _ = (FiniteLaw.uniform : FiniteLaw (T → A)).expect g :=
      uniform_prod_expect_fst g
    _ = (FiniteLaw.uniform : FiniteLaw (T → A)).expect
        (fun y => f (extendFrom T y)) := rfl

/-- Degree-`<k` polynomial seeds. -/
abbrev Seed (F : Type*) [Semiring F] (k : ℕ) := Polynomial.degreeLT F k

/-- Evaluate a seed at every site and recode the field value as an alphabet
symbol. -/
def generate [Field F] (points : ι → F) (alphabet : F ≃ A)
    {k : ℕ} (seed : Seed F k) : ι → A :=
  fun i => alphabet ((seed : F[X]).eval (points i))

/-- The finite output law obtained from a uniform polynomial seed. -/
def generatedLaw [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A]
    [Field F] [Fintype F] [DecidableEq F]
    (points : ι → F) (alphabet : F ≃ A) (k : ℕ) : FiniteLaw (ι → A) := by
  letI : Fintype (Seed F k) :=
    Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).toEquiv.symm
  letI : Nonempty (Seed F k) := ⟨0⟩
  exact FiniteLaw.map (FiniteLaw.uniform : FiniteLaw (Seed F k))
    (generate points alphabet)

/-- On a set of exactly `k` sites, polynomial evaluation followed by alphabet
recoding is an equivalence.  This is the Lagrange-interpolation heart of the
generator. -/
def evaluationEquiv [DecidableEq ι] [Field F]
    (points : ι → F) (alphabet : F ≃ A) (k : ℕ)
    (T : Finset ι) (hT : T.card = k) (hpoints : Function.Injective points) :
    Seed F k ≃ (T → A) := by
  subst k
  exact (Lagrange.funEquivDegreeLT (s := T) (v := points) hpoints.injOn).toEquiv.trans
    (Equiv.piCongrRight fun _ => alphabet)

@[simp] theorem evaluationEquiv_apply [DecidableEq ι] [Field F]
    (points : ι → F) (alphabet : F ≃ A) (k : ℕ)
    (T : Finset ι) (hT : T.card = k) (hpoints : Function.Injective points)
    (seed : Seed F k) (i : T) :
    evaluationEquiv points alphabet k T hT hpoints seed i =
      generate points alphabet seed i := by
  subst k
  rfl

/-- Exact expectation transfer on any set of exactly `k` sites. -/
theorem generated_expect_of_dependsOn_card_eq
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Nonempty A]
    [Field F] [Fintype F] [DecidableEq F]
    (points : ι → F) (alphabet : F ≃ A) (hpoints : Function.Injective points)
    (k : ℕ) (T : Finset ι) (hT : T.card = k)
    (f : (ι → A) → ℝ) (hf : DependsOn T f) :
    (generatedLaw points alphabet k).expect f =
      (FiniteLaw.uniform : FiniteLaw (T → A)).expect
        (fun y => f (extendFrom T y)) := by
  classical
  letI : Fintype (Seed F k) :=
    Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).toEquiv.symm
  letI : Nonempty (Seed F k) := ⟨0⟩
  let evalE : Seed F k ≃ (T → A) :=
    evaluationEquiv points alphabet k T hT hpoints
  let g : (T → A) → ℝ := fun y => f (extendFrom T y)
  have hfactor (seed : Seed F k) :
      f (generate points alphabet seed) = g (evalE seed) := by
    apply hf (generate points alphabet seed) (extendFrom T (evalE seed))
    intro i hi
    have heval : evalE seed ⟨i, hi⟩ = generate points alphabet seed i := by
      exact evaluationEquiv_apply points alphabet k T hT hpoints seed ⟨i, hi⟩
    simpa [extendFrom, hi] using heval.symm
  calc
    (generatedLaw points alphabet k).expect f =
        (FiniteLaw.uniform : FiniteLaw (Seed F k)).expect
          (fun seed => f (generate points alphabet seed)) := by
      exact FiniteLaw.map_expect _ _ _
    _ = (FiniteLaw.uniform : FiniteLaw (Seed F k)).expect
          (fun seed => g (evalE seed)) := by
      apply FiniteLaw.expect_congr
      exact hfactor
    _ = (FiniteLaw.uniform : FiniteLaw (T → A)).expect g :=
      uniform_expect_through_equiv evalE g
    _ = (FiniteLaw.uniform : FiniteLaw (T → A)).expect
        (fun y => f (extendFrom T y)) := rfl

/-- Uniform polynomial outputs agree with the uniform full-function law on
all marginals through order `k`. -/
theorem generatedLaw_matches_uniform
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Nonempty A]
    [Field F] [Fintype F] [DecidableEq F]
    (points : ι → F) (alphabet : F ≃ A) (hpoints : Function.Injective points)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    MatchesUpTo (generatedLaw points alphabet k)
      (FiniteLaw.uniform : FiniteLaw (ι → A)) k := by
  intro S hS f hf
  obtain ⟨T, hST, hTuniv, hTcard⟩ :=
    Finset.exists_subsuperset_card_eq (s := S) (t := Finset.univ)
      (Finset.subset_univ S) hS (by simpa using hk)
  have hfT : DependsOn T f := by
    intro x y hagree
    exact hf x y (fun i hi => hagree i (hST hi))
  calc
    (generatedLaw points alphabet k).expect f =
        (FiniteLaw.uniform : FiniteLaw (T → A)).expect
          (fun y => f (extendFrom T y)) :=
      generated_expect_of_dependsOn_card_eq
        points alphabet hpoints k T hTcard f hfT
    _ = (FiniteLaw.uniform : FiniteLaw (ι → A)).expect f :=
      (uniform_full_expect_of_dependsOn T f hfT).symm

/-- A product of identical uniform coordinate laws is the uniform law on the
whole function space. -/
theorem independentProduct_uniform_eq_uniform
    [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] :
    FiniteLaw.independentProduct
        (fun _ : ι => (FiniteLaw.uniform : FiniteLaw A)) =
      (FiniteLaw.uniform : FiniteLaw (ι → A)) := by
  classical
  apply FiniteLaw.ext_weight
  funext x
  simp [FiniteLaw.independentProduct_weight, FiniteLaw.uniform_weight,
    Fintype.card_fun]

/-- The one-site signed-hash selector law is literally uniform. -/
theorem selectorLaw_eq_uniform {b : ℕ} [Nonempty (SignedHash b)] (hb : 0 < b) :
    selectorLaw b hb = (FiniteLaw.uniform : FiniteLaw (SignedHash b)) := by
  apply FiniteLaw.ext_weight
  funext x
  simp [selectorLaw, FiniteLaw.uniform_weight, Fintype.card_prod, card_sign]
  ring

/-- Consequently the fully independent raw SparseStack law is uniform on
the whole combined-selector function space. -/
theorem rawSampleLaw_eq_uniform {s b n : ℕ} [Nonempty (SignedHash b)] (hb : 0 < b) :
    rawSampleLaw s b n hb =
      (FiniteLaw.uniform : FiniteLaw (RawSample s b n)) := by
  rw [rawSampleLaw]
  simp_rw [selectorLaw_eq_uniform hb]
  exact independentProduct_uniform_eq_uniform

/-- Exact-cardinality subcase: polynomial outputs recoded by an equivalence
`F ≃ SignedHash b` satisfy the SparseStack `MatchesUpTo` premise.  This forces
`|F| = 2b`; the balanced theorem below is the general construction used when
the field must also contain all `sn` site labels. -/
theorem generatedLaw_matches_rawSampleLaw
    {s b n k : ℕ} (hb : 0 < b)
    [Field F] [Fintype F] [DecidableEq F]
    (points : (Fin s × Fin n) → F)
    (alphabet : F ≃ SignedHash b) (hpoints : Function.Injective points)
    (hk : k ≤ Fintype.card (Fin s × Fin n)) :
    MatchesUpTo (generatedLaw points alphabet k)
      (rawSampleLaw s b n hb) k := by
  letI : Nonempty (SignedHash b) := ⟨(⟨0, hb⟩, Sign.plus)⟩
  rw [rawSampleLaw_eq_uniform hb]
  exact generatedLaw_matches_uniform points alphabet hpoints k hk

section BalancedAlphabet

variable {R : Type*}

/-- Separate the first and second coordinates of a family of pairs. -/
def piProdEquiv : (ι → A × R) ≃ ((ι → A) × (ι → R)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x := fun i => (x.1 i, x.2 i)
  left_inv x := by ext i <;> rfl
  right_inv x := by rcases x with ⟨x, y⟩; rfl

/-- Project a family of pairs onto its first coordinates. -/
def firstCoordinates (x : ι → A × R) : ι → A := fun i => (x i).1

/-- Uniform pair-valued functions project to uniform first-coordinate
functions. -/
theorem uniform_pair_functions_expect_first
    [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype R]
    [Nonempty A] [Nonempty R] (f : (ι → A) → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (ι → A × R)).expect
        (fun x => f (firstCoordinates x)) =
      (FiniteLaw.uniform : FiniteLaw (ι → A)).expect f := by
  classical
  calc
    (FiniteLaw.uniform : FiniteLaw (ι → A × R)).expect
        (fun x => f (firstCoordinates x)) =
        (FiniteLaw.uniform : FiniteLaw ((ι → A) × (ι → R))).expect
          (fun x => f x.1) :=
      uniform_expect_through_equiv (piProdEquiv (ι := ι) (A := A) (R := R))
        (fun x => f x.1)
    _ = (FiniteLaw.uniform : FiniteLaw (ι → A)).expect f :=
      uniform_prod_expect_fst f

/-- Balanced alphabet reduction: evaluate in `F`, identify `F` with
`A × R`, and retain only the `A` coordinate.  Every `A` symbol has exactly
`|R|` field preimages. -/
def generateBalanced [Field F] (points : ι → F)
    (alphabetSplit : F ≃ A × R) {k : ℕ} (seed : Seed F k) : ι → A :=
  firstCoordinates (generate points alphabetSplit seed)

/-- Output law of the balanced polynomial generator. -/
def balancedGeneratedLaw [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A]
    [Field F] [Fintype F] [DecidableEq F]
    (points : ι → F) (alphabetSplit : F ≃ A × R) (k : ℕ) :
    FiniteLaw (ι → A) := by
  letI : Fintype (Seed F k) :=
    Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).toEquiv.symm
  letI : Nonempty (Seed F k) := ⟨0⟩
  exact FiniteLaw.map (FiniteLaw.uniform : FiniteLaw (Seed F k))
    (generateBalanced points alphabetSplit)

/-- The balanced generator has uniform marginals through order `k`.  This is
the form needed when the field is larger than the selector alphabet. -/
theorem balancedGeneratedLaw_matches_uniform
    [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype R] [Nonempty R]
    [Field F] [Fintype F] [DecidableEq F]
    (points : ι → F) (alphabetSplit : F ≃ A × R)
    (hpoints : Function.Injective points) (k : ℕ)
    (hk : k ≤ Fintype.card ι) :
    MatchesUpTo (balancedGeneratedLaw points alphabetSplit k)
      (FiniteLaw.uniform : FiniteLaw (ι → A)) k := by
  classical
  letI : Fintype (Seed F k) :=
    Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).toEquiv.symm
  letI : Nonempty (Seed F k) := ⟨0⟩
  have hpair := generatedLaw_matches_uniform
    (A := A × R) points alphabetSplit hpoints k hk
  intro S hS f hf
  let lifted : (ι → A × R) → ℝ := fun x => f (firstCoordinates x)
  have hlift : DependsOn S lifted := by
    intro x y hagree
    apply hf (firstCoordinates x) (firstCoordinates y)
    intro i hi
    exact congrArg Prod.fst (hagree i hi)
  calc
    (balancedGeneratedLaw points alphabetSplit k).expect f =
        (FiniteLaw.uniform : FiniteLaw (Seed F k)).expect
          (fun seed => f (generateBalanced points alphabetSplit seed)) := by
      exact FiniteLaw.map_expect _ _ _
    _ = (generatedLaw points alphabetSplit k).expect lifted := by
      symm
      change
        (FiniteLaw.map (FiniteLaw.uniform : FiniteLaw (Seed F k))
          (generate points alphabetSplit)).expect lifted = _
      rw [FiniteLaw.map_expect]
      rfl
    _ = (FiniteLaw.uniform : FiniteLaw (ι → A × R)).expect lifted :=
      hpair S hS lifted hlift
    _ = (FiniteLaw.uniform : FiniteLaw (ι → A)).expect f :=
      uniform_pair_functions_expect_first f

/-- Balanced polynomial outputs satisfy the exact signed-hash marginal
premise even when the field has a nontrivial residual factor. -/
theorem balancedGeneratedLaw_matches_rawSampleLaw
    {s b n k : ℕ} (hb : 0 < b)
    {R : Type*} [Fintype R] [Nonempty R]
    [Field F] [Fintype F] [DecidableEq F]
    (points : (Fin s × Fin n) → F)
    (alphabetSplit : F ≃ SignedHash b × R)
    (hpoints : Function.Injective points)
    (hk : k ≤ Fintype.card (Fin s × Fin n)) :
    MatchesUpTo (balancedGeneratedLaw points alphabetSplit k)
      (rawSampleLaw s b n hb) k := by
  letI : Nonempty (SignedHash b) := ⟨(⟨0, hb⟩, Sign.plus)⟩
  rw [rawSampleLaw_eq_uniform hb]
  exact balancedGeneratedLaw_matches_uniform
    points alphabetSplit hpoints k hk

end BalancedAlphabet

section BinaryGaloisField

/-- The binary Galois field with `2^u` elements. -/
abbrev BinaryField (u : ℕ) := GaloisField 2 u

noncomputable instance binaryFieldFintype (u : ℕ) : Fintype (BinaryField u) :=
  Fintype.ofFinite (BinaryField u)

noncomputable instance binaryFieldDecidableEq (u : ℕ) : DecidableEq (BinaryField u) :=
  Classical.decEq (BinaryField u)

theorem binaryField_card {u : ℕ} (hu : u ≠ 0) :
    Fintype.card (BinaryField u) = 2 ^ u := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 u hu

/-- Exact cardinality of the polynomial seed space over an arbitrary finite
field. -/
theorem seed_card [Field F] [Fintype F] (k : ℕ) :
    letI : Fintype (Seed F k) :=
      Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).toEquiv.symm
    Fintype.card (Seed F k) = Fintype.card F ^ k := by
  letI : Fintype (Seed F k) :=
    Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).toEquiv.symm
  calc
    Fintype.card (Seed F k) = Fintype.card (Fin k → F) :=
      Fintype.card_congr (Polynomial.degreeLTEquiv F k).toEquiv
    _ = Fintype.card F ^ k := by simp

/-- A degree-`<k` seed over `GF(2^u)` has exactly `2^(u*k)` possible values,
so `u*k` is its exact binary seed exponent. -/
theorem binary_seed_card {u k : ℕ} (hu : u ≠ 0) :
    letI : Fintype (Seed (BinaryField u) k) :=
      Fintype.ofEquiv (Fin k → BinaryField u)
        (Polynomial.degreeLTEquiv (BinaryField u) k).toEquiv.symm
    Fintype.card (Seed (BinaryField u) k) = 2 ^ (u * k) := by
  letI : Fintype (Seed (BinaryField u) k) :=
    Fintype.ofEquiv (Fin k → BinaryField u)
      (Polynomial.degreeLTEquiv (BinaryField u) k).toEquiv.symm
  rw [seed_card, binaryField_card hu]
  exact (pow_mul 2 u k).symm

/-- Noncomputably choose an embedding of all SparseStack sites into the
binary field. -/
def dyadicPointEmbedding (u s n : ℕ) (hu : u ≠ 0)
    (hcapacity : s * n ≤ 2 ^ u) :
    (Fin s × Fin n) ↪ BinaryField u :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [binaryField_card hu] using hcapacity) :
      Nonempty ((Fin s × Fin n) ↪ BinaryField u))

/-- The corresponding distinct field points. -/
def dyadicPoints (u s n : ℕ) (hu : u ≠ 0) (hcapacity : s * n ≤ 2 ^ u) :
    (Fin s × Fin n) → BinaryField u :=
  dyadicPointEmbedding u s n hu hcapacity

theorem dyadicPoints_injective (u s n : ℕ) (hu : u ≠ 0)
    (hcapacity : s * n ≤ 2 ^ u) :
    Function.Injective (dyadicPoints u s n hu hcapacity) :=
  (dyadicPointEmbedding u s n hu hcapacity).injective

/-- Residual fiber used when `GF(2^u)` is larger than a `2^v`-symbol
combined-selector alphabet. -/
abbrev DyadicResidual (u v : ℕ) := Fin (2 ^ (u - v))

/-- For `1 ≤ v ≤ u`, split `GF(2^u)` into a signed-hash alphabet of size
`2^v = 2 * 2^(v-1)` and a residual fiber of size `2^(u-v)`.  The equivalence
is noncanonical, but every alphabet symbol has exactly the same number of
preimages. -/
def dyadicAlphabetSplit (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    BinaryField u ≃
      SignedHash (2 ^ (v - 1)) × DyadicResidual u v :=
  Fintype.equivOfCardEq (by
    have hu : u ≠ 0 := by omega
    rw [binaryField_card hu, Fintype.card_prod, Fintype.card_prod,
      card_sign, Fintype.card_fin, Fintype.card_fin]
    symm
    calc
      (2 ^ (v - 1) * 2) * 2 ^ (u - v) =
          2 ^ v * 2 ^ (u - v) := by
        rw [← pow_succ]
        congr 2
        omega
      _ = 2 ^ (v + (u - v)) := (pow_add 2 v (u - v)).symm
      _ = 2 ^ u := by rw [Nat.add_sub_of_le hvu])

/-- The balanced binary-field generator for a SparseStack selector alphabet
of size `2^v`. -/
def dyadicGeneratedLaw (u v s n k : ℕ)
    (hu : u ≠ 0) (hv : 0 < v) (hvu : v ≤ u)
    (hcapacity : s * n ≤ 2 ^ u) :
    FiniteLaw (RawSample s (2 ^ (v - 1)) n) :=
  balancedGeneratedLaw
    (dyadicPoints u s n hu hcapacity)
    (dyadicAlphabetSplit u v hv hvu) k

/-- The binary-field construction genuinely supplies the signed-hash
`MatchesUpTo` premise.  The field-size condition is the standard
`sn ≤ 2^u`, while `v ≤ u` is exactly the divisibility condition for the
`2^v` selector alphabet. -/
theorem dyadicGeneratedLaw_matches_rawSampleLaw
    (u v s n k : ℕ) (hu : u ≠ 0) (hv : 0 < v) (hvu : v ≤ u)
    (hcapacity : s * n ≤ 2 ^ u) (hk : k ≤ s * n) :
    MatchesUpTo (dyadicGeneratedLaw u v s n k hu hv hvu hcapacity)
      (rawSampleLaw s (2 ^ (v - 1)) n (pow_pos (by omega) _)) k := by
  apply balancedGeneratedLaw_matches_rawSampleLaw
    (F := BinaryField u) (R := DyadicResidual u v)
    (pow_pos (by omega) _)
    (dyadicPoints u s n hu hcapacity)
    (dyadicAlphabetSplit u v hv hvu)
    (dyadicPoints_injective u s n hu hcapacity)
  simpa [Fintype.card_prod] using hk

end BinaryGaloisField

end

end SparseStackSeededGenerator

end SparseFock
