/-
Vendored from DiarHaidary/Nelson-Nguyen-conjecture-upper-bound-palomar
@ 3fdbf2cbb26c10c18bc799fa63fbd3a768f6f0e2 (`SparseFockFormal/SparseStackLimitedIndependence.lean`, MIT,
Copyright (c) 2026 Diar Heidary). Changes: import paths; only the declarations up to the matrix Markov tail are kept.
-/
import SparseStackCert.Vendor.FiniteLocalMoments
import SparseStackV3.Base.MatrixTail
import SparseStackV3.Base.SparseStackDistribution
import Mathlib.Tactic

/-!
# Limited-independence transfer for SparseStack

The primitive random variables in SparseStack are the *combined* selectors
`Z_(g,i) = (h_g(i), sigma_(g,i))`.  This module proves, without a generator
assumption, that exact `4q`-coordinate marginal agreement with the fully
independent selector law preserves the `2q` trace moment exactly.

The proof is a checked degree argument.  The pointwise hollow Gram identity
makes each Gram-error entry an additive sum of terms depending on two
combined selectors.  Matrix multiplication adds local interaction degrees,
so an entry of the `r`-th matrix power has degree at most `2r`, and its trace
has the same degree.  Taking `r = 2q` gives the advertised `4q` count.

The final theorems apply finite-law matrix Markov directly to an arbitrary
law satisfying this marginal premise.  No polynomial hash construction or
seed-length claim is asserted here: those are separate generator facts, not
needed for the distributional theorem formalized below.
-/

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace SparseFock

namespace SparseStackLimitedIndependence

open ParsevalFrame SparseStackModel SparseStackDistribution
open FiniteLocalMoments FiniteLocalMoments.HasLocalDegree
-- (upstream also opened SparseIIDCoupling ConcreteLadder FiniteHilbert; not needed here)

noncomputable section

variable {s b n d : ℕ}

/-- The inner product belonging to one hollow Gram summand depends on only
the two combined selectors indexed by `(g,i)` and `(g,j)`. -/
theorem signedBasis_inner_hasLocalDegree_two
    (g : Fin s) (i j : Fin n) :
    HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) 2
      (fun z : RawSample s b n =>
        ⟪signedBasis (toSample z) g i, signedBasis (toSample z) g j⟫_ℝ) := by
  apply HasLocalDegree.atom {(g, i), (g, j)} _
  · simpa using
      (Finset.card_insert_le (g, i) ({(g, j)} : Finset (Fin s × Fin n)))
  · intro z z' hagree
    have hi : z (g, i) = z' (g, i) := by
      exact hagree (g, i) (by simp)
    have hj : z (g, j) = z' (g, j) := by
      exact hagree (g, j) (by simp)
    change
      ⟪signedBasis (toSample z) g i, signedBasis (toSample z) g j⟫_ℝ =
        ⟪signedBasis (toSample z') g i, signedBasis (toSample z') g j⟫_ℝ
    rw [inner_signedBasis, inner_signedBasis]
    simp only [toSample_hash, toSample_sign]
    have hiHash := congrArg (fun x : SignedHash b => x.1) hi
    have hjHash := congrArg (fun x : SignedHash b => x.1) hj
    have hiSign := congrArg (fun x : SignedHash b => x.2) hi
    have hjSign := congrArg (fun x : SignedHash b => x.2) hj
    simp only [hiHash, hjHash, hiSign, hjSign]
    rfl

/-- Every scalar entry of the pointwise SparseStack Gram error has local
interaction degree at most two.  The proof uses the exact hollow identity,
so no independence is involved. -/
theorem gramError_entry_hasLocalDegree_two
    (hs : 0 < s) (F : Frame n d) (a c : Fin d) :
    HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) 2
      (fun z : RawSample s b n => (gramError F (toSample z)) a c) := by
  have hinner (g : Fin s) (i j : Fin n) :
      HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) 2
        (fun z : RawSample s b n =>
          ⟪signedBasis (toSample z) g i,
            signedBasis (toSample z) g j⟫_ℝ * F.u i a * F.u j c) := by
    have h := signedBasis_inner_hasLocalDegree_two
      (b := b) g i j
    have hscaled := HasLocalDegree.smul (F.u i a * F.u j c) h
    convert hscaled using 1
    funext z
    ring
  have hsum :
      HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) 2
        (fun z : RawSample s b n =>
          ∑ g, ∑ i, ∑ j ∈ Finset.univ.erase i,
            ⟪signedBasis (toSample z) g i,
              signedBasis (toSample z) g j⟫_ℝ * F.u i a * F.u j c) := by
    apply HasLocalDegree.sum_fintype
    intro g
    apply HasLocalDegree.sum_fintype
    intro i
    apply HasLocalDegree.sum_finset (Finset.univ.erase i)
      (fun j z =>
        ⟪signedBasis (toSample z) g i,
          signedBasis (toSample z) g j⟫_ℝ * F.u i a * F.u j c)
    intro j hj
    exact hinner g i j
  have hscaled := HasLocalDegree.smul (1 / (s : ℝ)) hsum
  apply HasLocalDegree.congr hscaled
  funext z
  have hblock := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A a c)
    (gramError_eq_block_first F (toSample z) hs)
  simpa using hblock.symm

/-- An entry of the `r`-th Gram-error power has interaction degree at most
`2r`.  This recursive noncommutative expansion is the formal word count. -/
theorem gramError_pow_entry_hasLocalDegree
    (hs : 0 < s) (F : Frame n d) (r : ℕ) (a c : Fin d) :
    HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) (2 * r)
      (fun z : RawSample s b n => ((gramError F (toSample z)) ^ r) a c) := by
  induction r generalizing a c with
  | zero =>
      simpa using
        (HasLocalDegree.constant (ι := Fin s × Fin n)
          (α := SignedHash b) 0 ((1 : Matrix (Fin d) (Fin d) ℝ) a c))
  | succ r ihr =>
      have hsum :
          HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b)
            (2 * r + 2)
            (fun z : RawSample s b n =>
              ∑ x : Fin d,
                ((gramError F (toSample z)) ^ r) a x *
                  (gramError F (toSample z)) x c) := by
        apply HasLocalDegree.sum_fintype
        intro x
        exact HasLocalDegree.mul (ihr a x)
          (gramError_entry_hasLocalDegree_two (b := b) hs F x c)
      have hdegree :
          HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b)
            (2 * (Nat.succ r))
            (fun z : RawSample s b n =>
              ∑ x : Fin d,
                ((gramError F (toSample z)) ^ r) a x *
                  (gramError F (toSample z)) x c) := by
        simpa [Nat.mul_succ] using hsum
      apply HasLocalDegree.congr hdegree
      funext z
      rw [pow_succ, Matrix.mul_apply]

/-- The `r`-th trace-power observable also has local degree at most `2r`. -/
theorem trace_power_hasLocalDegree
    (hs : 0 < s) (F : Frame n d) (r : ℕ) :
    HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) (2 * r)
      (fun z : RawSample s b n =>
        ((gramError F (toSample z)) ^ r).trace) := by
  have hsum :
      HasLocalDegree (ι := Fin s × Fin n) (α := SignedHash b) (2 * r)
        (fun z : RawSample s b n =>
          ∑ a : Fin d, ((gramError F (toSample z)) ^ r) a a) := by
    apply HasLocalDegree.sum_fintype
    intro a
    exact gramError_pow_entry_hasLocalDegree (b := b) hs F r a a
  apply HasLocalDegree.congr hsum
  funext z
  rfl

/-- **Exact `4q`-wise trace-moment transfer.**  If an arbitrary finite law on
combined signed-hash selectors has the same marginals through order `4q` as
the fully independent law, then its `2q` trace moment is identical to the
fully independent trace moment. -/
theorem trace_even_moment_eq_of_matchesUpTo_four_mul
    (hs : 0 < s) (hb : 0 < b) (F : Frame n d) (q : ℕ)
    (μ : FiniteLaw (RawSample s b n))
    (hmatch : MatchesUpTo μ (rawSampleLaw s b n hb) (4 * q)) :
    μ.expect (fun z => ((gramError F (toSample z)) ^ (2 * q)).trace) =
      (rawSampleLaw s b n hb).expect
        (fun z => ((gramError F (toSample z)) ^ (2 * q)).trace) := by
  apply HasLocalDegree.expect_eq_of_matchesUpTo hmatch
  have hdegree : 2 * (2 * q) = 4 * q := by omega
  simpa only [hdegree] using
    (trace_power_hasLocalDegree (b := b) hs F (2 * q))

/-- Matrix Markov for a `4q`-wise matching law, with the right side replaced
exactly by the corresponding fully independent trace moment. -/
theorem matrix_markov_tail_of_matchesUpTo_four_mul
    (hs : 0 < s) (hb : 0 < b) (F : Frame n d)
    (q : ℕ) (hq : 0 < q) (eps : ℝ) (heps : 0 < eps)
    (μ : FiniteLaw (RawSample s b n))
    (hmatch : MatchesUpTo μ (rawSampleLaw s b n hb) (4 * q)) :
    μ.prob {z | eps ≤ ‖gramError F (toSample z)‖} ≤
      (rawSampleLaw s b n hb).expect
          (fun z => ((gramError F (toSample z)) ^ (2 * q)).trace) /
        eps ^ (2 * q) := by
  have htail := MatrixTail.matrix_markov_tail μ
    (fun z => gramError F (toSample z))
    (fun z => MatrixTail.sparseStack_gramError_isHermitian F (toSample z))
    q hq eps heps
  rw [trace_even_moment_eq_of_matchesUpTo_four_mul hs hb F q μ hmatch] at htail
  exact htail


end

end SparseStackLimitedIndependence

end SparseFock
