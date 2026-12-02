module

public import Mathlib

/-!
# Correctness core of the output-sensitive sparse polynomial multiplication

This file proves the algebraic facts that `crates/sparsemul` (see
`research/04-sparse-polynomial-multiplication.md`) relies on. Exponent vectors are hashed into a
finite abelian group `ι` (in the implementation `ZMod (2 ^ k)`) by an additive map `h`.

* `bucket h p b` is the sum of the coefficients of `p` over the exponents hashed to `b`.
* `bucket_mul`: the buckets of a product are the cyclic convolution of the buckets of the
  factors, so they can be computed by a transform of length `|ι|`.
* `weighted P p` multiplies the coefficient of every exponent `e` by `P e`. For additive `P` it
  is a derivation (`weighted_mul`), so the buckets of `weighted P (f * g)` are two more
  convolutions (`bucket_weighted_mul`).
* `bucket_eq_coeff_of_unique`, `bucket_weighted_eq_of_unique`, `recover_exponent`: in a bucket
  that holds a single term `c x^e` of a polynomial, the quotient of the weighted and the plain
  bucket is `P e`. This holds for every polynomial, in particular for the residual
  `f * g - known` (`bucket_residual`), whatever terms `known` contains.
* `check_fails_card_le`: the final check at a random point accepts a wrong product with
  probability at most `max (deg f + deg g) (deg q) / |S|` (Schwartz–Zippel).

What is not proved here: the running time, the number of rounds, and the probability that a
bucket holding several terms passes for a single term.
-/

@[expose] public section

namespace EfficientAlgorithm.SparseMul

open MvPolynomial Finset

variable {σ K ι : Type*} [CommSemiring K] [DecidableEq ι]

/-- The sum of the coefficients of `p` over the exponents `e` with `h e = b`, as a linear form. -/
noncomputable def bucket (h : (σ →₀ ℕ) → ι) (b : ι) : MvPolynomial σ K →ₗ[K] K :=
  (basisMonomials σ K).constr K fun e ↦ if h e = b then 1 else 0

@[simp]
theorem bucket_monomial (h : (σ →₀ ℕ) → ι) (b : ι) (e : σ →₀ ℕ) (c : K) :
    bucket h b (monomial e c) = if h e = b then c else 0 := by
  have : monomial e c = c • basisMonomials σ K e := by
    simp [coe_basisMonomials, smul_monomial]
  rw [this, map_smul, bucket, Module.Basis.constr_basis]
  split_ifs <;> simp

/-- A bucket as a sum over the support. -/
theorem bucket_eq_sum (h : (σ →₀ ℕ) → ι) (b : ι) (p : MvPolynomial σ K) :
    bucket h b p = ∑ e ∈ p.support, if h e = b then p.coeff e else 0 := by
  refine (congrArg (bucket h b) p.as_sum).trans ?_
  rw [map_sum]
  simp

/-- Multiplies the coefficient of every exponent `e` by `P e`. -/
noncomputable def weighted (P : (σ →₀ ℕ) → K) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  (basisMonomials σ K).constr K fun e ↦ monomial e (P e)

@[simp]
theorem weighted_monomial (P : (σ →₀ ℕ) → K) (e : σ →₀ ℕ) (c : K) :
    weighted P (monomial e c) = monomial e (c * P e) := by
  have : monomial e c = c • basisMonomials σ K e := by
    simp [coe_basisMonomials, smul_monomial]
  rw [this, map_smul, weighted, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

/-- The weighted polynomial as a sum over the support. -/
theorem weighted_eq_sum (P : (σ →₀ ℕ) → K) (p : MvPolynomial σ K) :
    weighted P p = ∑ e ∈ p.support, monomial e (p.coeff e * P e) := by
  refine (congrArg (weighted P) p.as_sum).trans ?_
  rw [map_sum]
  simp

/-- The buckets of the weighted polynomial as a sum over the support. -/
theorem bucket_weighted_eq_sum (h : (σ →₀ ℕ) → ι) (b : ι) (P : (σ →₀ ℕ) → K)
    (p : MvPolynomial σ K) :
    bucket h b (weighted P p) = ∑ e ∈ p.support, if h e = b then p.coeff e * P e else 0 := by
  rw [weighted_eq_sum, map_sum]
  simp

/-- **Derivative trick.** For an additive weight, `weighted` satisfies the product rule. -/
theorem weighted_mul (P : (σ →₀ ℕ) → K) (hP : ∀ e e', P (e + e') = P e + P e')
    (f g : MvPolynomial σ K) :
    weighted P (f * g) = weighted P f * g + f * weighted P g := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | monomial e c =>
    induction g using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | monomial e' c' =>
      simp only [monomial_mul_monomial, weighted_monomial, hP]
      rw [← map_add]
      congr 1
      ring

section Convolution

variable [AddCommGroup ι] [Fintype ι]

/-- **Cyclic convolution.** For an additive hash, the buckets of a product are the convolution
over `ι` of the buckets of the factors. -/
theorem bucket_mul (h : (σ →₀ ℕ) → ι) (hh : ∀ e e', h (e + e') = h e + h e') (b : ι)
    (f g : MvPolynomial σ K) :
    bucket h b (f * g) = ∑ a : ι, bucket h a f * bucket h (b - a) g := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, sum_add_distrib]
  | monomial e c =>
    induction g using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq, sum_add_distrib]
    | monomial e' c' =>
      simp only [monomial_mul_monomial, bucket_monomial, hh, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [sum_eq_single (h e) (fun x _ hx ↦ by simp [Ne.symm hx])
        (fun hx ↦ absurd (mem_univ _) hx)]
      simp [eq_sub_iff_add_eq']

/-- The buckets of the weighted product are two convolutions of buckets of the inputs. -/
theorem bucket_weighted_mul (h : (σ →₀ ℕ) → ι) (hh : ∀ e e', h (e + e') = h e + h e')
    (P : (σ →₀ ℕ) → K) (hP : ∀ e e', P (e + e') = P e + P e') (b : ι)
    (f g : MvPolynomial σ K) :
    bucket h b (weighted P (f * g)) =
      ∑ a : ι, (bucket h a (weighted P f) * bucket h (b - a) g +
        bucket h a f * bucket h (b - a) (weighted P g)) := by
  rw [weighted_mul P hP, map_add, bucket_mul h hh, bucket_mul h hh, sum_add_distrib]

end Convolution

/-- If at most the exponent `e` of `p` is hashed to `b`, the bucket `b` is its coefficient. -/
theorem bucket_eq_coeff_of_unique (h : (σ →₀ ℕ) → ι) (b : ι) (p : MvPolynomial σ K)
    (e : σ →₀ ℕ) (he : h e = b) (huniq : ∀ e' ∈ p.support, h e' = b → e' = e) :
    bucket h b p = p.coeff e := by
  rw [bucket_eq_sum, sum_eq_single e]
  · simp [he]
  · intro e' he' hne
    rw [ite_eq_right_iff]
    exact fun hb ↦ absurd (huniq e' he' hb) hne
  · intro hmem
    simp [he, notMem_support_iff.mp hmem]

/-- In the same situation the weighted bucket is the coefficient times the weight of `e`. -/
theorem bucket_weighted_eq_of_unique (h : (σ →₀ ℕ) → ι) (b : ι) (P : (σ →₀ ℕ) → K)
    (p : MvPolynomial σ K) (e : σ →₀ ℕ) (he : h e = b)
    (huniq : ∀ e' ∈ p.support, h e' = b → e' = e) :
    bucket h b (weighted P p) = p.coeff e * P e := by
  rw [bucket_weighted_eq_sum, sum_eq_single e]
  · simp [he]
  · intro e' he' hne
    rw [ite_eq_right_iff]
    exact fun hb ↦ absurd (huniq e' he' hb) hne
  · intro hmem
    simp [he, notMem_support_iff.mp hmem]

section Field

variable {F : Type*} [Field F]

/-- **Exponent recovery.** In a bucket holding the single term `c x^e` of `p` (`c ≠ 0`), the
quotient of the weighted bucket by the plain bucket is the weight of `e`. -/
theorem recover_exponent (h : (σ →₀ ℕ) → ι) (b : ι) (P : (σ →₀ ℕ) → F)
    (p : MvPolynomial σ F) (e : σ →₀ ℕ) (he : h e = b) (hc : p.coeff e ≠ 0)
    (huniq : ∀ e' ∈ p.support, h e' = b → e' = e) :
    bucket h b (weighted P p) / bucket h b p = P e := by
  rw [bucket_weighted_eq_of_unique h b P p e he huniq, bucket_eq_coeff_of_unique h b p e he huniq,
    mul_div_cancel_left₀ _ hc]

/-- **The residual is exact.** Whatever polynomial `known` has been subtracted (correct terms
or not), the buckets of `f * g - known` are the convolution of the input buckets minus the
buckets of `known`; no error accumulates. -/
theorem bucket_residual [AddCommGroup ι] [Fintype ι] (h : (σ →₀ ℕ) → ι)
    (hh : ∀ e e', h (e + e') = h e + h e') (b : ι) (f g known : MvPolynomial σ F) :
    bucket h b (f * g - known) =
      ∑ a : ι, bucket h a f * bucket h (b - a) g - bucket h b known := by
  rw [map_sub, bucket_mul h hh]

/-- **Final check.** If `q ≠ f * g`, the points of `S ^ n` at which `f x * g x = q x` are at
most a fraction `max (deg f + deg g) (deg q) / |S|` of all points. -/
theorem check_fails_card_le [DecidableEq F] {n : ℕ} (f g q : MvPolynomial (Fin n) F)
    (hq : q ≠ f * g) (S : Finset F) :
    (#{x ∈ Fintype.piFinset fun _ : Fin n ↦ S | eval x f * eval x g = eval x q} : ℚ≥0) /
        (#S : ℚ≥0) ^ n ≤
      (max (f.totalDegree + g.totalDegree) q.totalDegree : ℕ) / (#S : ℚ≥0) := by
  have hne : f * g - q ≠ 0 := fun h0 ↦ hq (sub_eq_zero.mp h0).symm
  have hdeg : (f * g - q).totalDegree ≤ max (f.totalDegree + g.totalDegree) q.totalDegree :=
    (totalDegree_sub _ _).trans (max_le_max (totalDegree_mul _ _) le_rfl)
  calc
    _ = (#{x ∈ Fintype.piFinset fun _ : Fin n ↦ S | eval x (f * g - q) = 0} : ℚ≥0) /
          (#S : ℚ≥0) ^ n := by
      simp only [map_sub, map_mul, sub_eq_zero]
    _ ≤ (f * g - q).totalDegree / (#S : ℚ≥0) := schwartz_zippel_totalDegree hne S
    _ ≤ _ := by gcongr

end Field

end EfficientAlgorithm.SparseMul
