import SparseStackCert.Sound
import SparseStackCert.Vendor.SparseStackSeededGenerator

/-!
# Certificates for an implementable seeded hash

`certified_sparseStack` (in `Sound.lean`) is about the fully independent sketch law. An
implementation draws its buckets and signs from a short seed instead. Here the law is the
polynomial-evaluation generator of the upstream Version 2 development: a uniformly random
polynomial of degree `< 4q` over a finite field `F`, evaluated at distinct points (one per
(block, row) site), with each value mapped through a bijection `F ≃ (bucket, sign) × R` and the
first component kept.

Its marginals agree with the fully independent law through order `4q`
(`balancedGeneratedLaw_matches_rawSampleLaw`), so the `2q`-th trace moment is the same
(`trace_even_moment_eq_of_matchesUpTo_four_mul`), and the same kernel-checked certificate
bounds the failure probability. The statement is generic in the field, the points and the
bijection, so a concrete implementation (for example `GF(2^64)` with an irreducible modulus,
site indices as field elements, and a fixed bit layout) is an instance of it.
-/

namespace SparseStackCert

open SparseStackV3
open SparseFock ParsevalFrame SparseStackModel SparseStackDistribution FiniteLocalMoments
open SparseFock.SparseStackSeededGenerator
open scoped Matrix.Norms.L2Operator

theorem certified_seeded {n d s b q P δn δd εn εd : ℕ}
    {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype R] [Nonempty R]
    (Fr : Frame n d) (hd : 1 ≤ d) (hs : 0 < s) (hb : 2 ≤ b) (hq : 0 < q)
    (hδd : 0 < δd) (hεd : 0 < εd) (hεn : 0 < εn)
    (points : (Fin s × Fin n) → F) (hpoints : Function.Injective points)
    (split : F ≃ SignedHash b × R) (hk : 4 * q ≤ s * n)
    (hc : check P d s b q δn δd εn εd = true) :
    (balancedGeneratedLaw points split (4 * q)).prob
      {z | (εn : ℝ) / εd ≤ ‖gramError Fr (toSample z)‖} ≤ (δn : ℝ) / δd := by
  have hb0 : 0 < b := by omega
  set μ := balancedGeneratedLaw points split (4 * q)
  set ε : ℝ := (εn : ℝ) / εd
  have hε : 0 < ε := by positivity
  have hm : MatchesUpTo μ (rawSampleLaw s b n hb0) (4 * q) :=
    balancedGeneratedLaw_matches_rawSampleLaw hb0 points split hpoints
      (by simpa using hk)
  have htail := MatrixTail.matrix_markov_tail μ (fun z => gramError Fr (toSample z))
    (fun z => MatrixTail.sparseStack_gramError_isHermitian Fr (toSample z)) q hq ε hε
  rw [SparseStackLimitedIndependence.trace_even_moment_eq_of_matchesUpTo_four_mul
    hs hb0 Fr q μ hm] at htail
  have hmom := FullTheorem.moment_bound hd hs hb Fr q
  have hcert := check_sound (P := P) hd hs hb hδd hεd hc
  unfold MainTheorem.RetainedProbabilityCertificate at hcert
  have hpow : (0 : ℝ) < ε ^ (2 * q) := pow_pos hε _
  calc μ.prob {z | ε ≤ ‖gramError Fr (toSample z)‖}
      ≤ (rawSampleLaw s b n hb0).expect
          (fun z => ((gramError Fr (toSample z)) ^ (2 * q)).trace) / ε ^ (2 * q) := htail
    _ ≤ (d : ℝ) * Retained.energy d s b q / ε ^ (2 * q) :=
        div_le_div_of_nonneg_right hmom hpow.le
    _ ≤ (δn : ℝ) / δd := by
        rw [div_le_iff₀ hpow]; exact hcert

end SparseStackCert
