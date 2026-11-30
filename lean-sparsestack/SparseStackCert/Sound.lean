import SparseStackCert.Check

/-!
# Soundness of the certificate check

`check_sound`: if `check P d s b q δn δd εn εd = true` then
`d * energy d s b q ≤ (δn/δd) * (εn/εd)^(2q)`, the scalar hypothesis of the upstream
`MainTheorem.sparseStack_of_retainedSectorInput`. `certified_sparseStack` combines the two.
-/

namespace SparseStackCert

open SparseStackV3 Matrix
open SparseFock ParsevalFrame SparseStackModel SparseStackDistribution
open scoped BigOperators Matrix.Norms.L2Operator

/-! ## Arithmetic helpers -/

theorem le_divUp_mul (a c : ℕ) (hc : 0 < c) : a ≤ divUp a c * c := by
  unfold divUp
  have h := Nat.lt_div_mul_add (a := a + c - 1) hc
  omega

theorem le_divUp_mul_real (a c : ℕ) (hc : 0 < c) : (a : ℝ) ≤ (divUp a c : ℝ) * c := by
  exact_mod_cast le_divUp_mul a c hc

theorem two_pow_pos' (P : ℕ) : (0 : ℝ) < 2 ^ P := by positivity

/-- `√(A/k) · 2^P ≤ sqrtUp P A k`. -/
theorem sqrt_mul_le_sqrtUp (P A k : ℕ) (hk : 0 < k) :
    Real.sqrt ((A : ℝ) / k) * 2 ^ P ≤ sqrtUp P A k := by
  set N := divUp (A * 4 ^ P) k
  have hN : ((A : ℝ) * 4 ^ P) ≤ (N : ℝ) * k := by
    have := le_divUp_mul_real (A * 4 ^ P) k hk
    simpa [N] using this
  have hr : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  have hr' : (N : ℝ) ≤ ((sqrtUp P A k : ℕ) : ℝ) ^ 2 := by
    unfold sqrtUp
    rw [sq]
    exact_mod_cast hr.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : ((2 : ℝ) ^ P) ^ 2 = 4 ^ P := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hX : (A : ℝ) / k * ((2 : ℝ) ^ P) ^ 2 ≤ ((sqrtUp P A k : ℕ) : ℝ) ^ 2 := by
    rw [h4, div_mul_eq_mul_div, div_le_iff₀ hkpos]
    calc (A : ℝ) * 4 ^ P ≤ N * k := hN
      _ ≤ ((sqrtUp P A k : ℕ) : ℝ) ^ 2 * k := by gcongr
  have h2 : (0 : ℝ) ≤ 2 ^ P := by positivity
  calc Real.sqrt ((A : ℝ) / k) * 2 ^ P
      = Real.sqrt ((A : ℝ) / k * ((2 : ℝ) ^ P) ^ 2) := by
        rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (((sqrtUp P A k : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hX
    _ = (sqrtUp P A k : ℝ) := Real.sqrt_sq (by positivity)

/-- From `S · 2^P ≤ r` to `S / m ≤ ⌈r/m⌉ / 2^P`. -/
theorem div_le_divUp (P : ℕ) (S : ℝ) (r m : ℕ) (hm : 0 < m) (h : S * 2 ^ P ≤ r) :
    S / m ≤ (divUp r m : ℝ) / 2 ^ P := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ hmr (two_pow_pos' P)]
  calc S * 2 ^ P ≤ r := h
    _ ≤ (divUp r m : ℝ) * m := le_divUp_mul_real r m hm

/-- One square-root term. -/
theorem sqrt_term (P A k : ℕ) (hk : 0 < k) (X : ℝ) (hX : X = (A : ℝ) / k) :
    Real.sqrt X * 2 ^ P ≤ sqrtUp P A k := by
  subst hX; exact sqrt_mul_le_sqrtUp P A k hk

/-! ## Entrywise majorant of `J` -/

section Entries

variable (P d s b : ℕ) (hd : 1 ≤ d) (hs : 0 < s) (hb : 2 ≤ b)
include hd hs hb

omit hd in
theorem m_pos : 0 < s * b := Nat.mul_pos hs (by omega)

omit hd hs hb in
theorem cast_m : ((s : ℝ) * b) = ((s * b : ℕ) : ℝ) := by push_cast; ring

theorem diag_le (L H : ℕ) :
    Retained.diagEntry d ((s : ℝ) * b) b L H ≤
      (divUp (diagNum d b L H * 2 ^ P) (s * b) : ℝ) / 2 ^ P := by
  have hm := m_pos s b hs hb
  have hnum : ((diagNum d b L H : ℕ) : ℝ) =
      ((if 0 < L then (d : ℝ) + 2 * (L : ℝ) - 1 else 0)
        + (if 0 < L ∧ 0 < H then ((b : ℝ) - 1) * (MarkedSwap.C L H : ℝ) else 0)) := by
    unfold diagNum
    split_ifs with h1 h2 <;> push_cast [Nat.cast_sub (by omega : 1 ≤ d + 2 * L),
      Nat.cast_sub (by omega : 1 ≤ b)] <;> ring_nf
  unfold Retained.diagEntry
  rw [← hnum, cast_m s b]
  apply div_le_divUp P _ _ _ hm
  push_cast; exact le_refl _

theorem light_le (L : ℕ) :
    Retained.edgeLightPair d ((s : ℝ) * b) L ≤ (wLight P d (s * b) L : ℝ) / 2 ^ P := by
  have hm := m_pos s b hs hb
  unfold Retained.edgeLightPair wLight
  rw [cast_m s b]
  apply div_le_divUp P _ _ _ hm
  apply sqrt_term P _ 1 one_pos
  push_cast; ring

theorem mixed_le (L H : ℕ) (hL : 2 ≤ L) :
    Retained.edgeMixedUp d ((s : ℝ) * b) b L H ≤ (wMixed P d b (s * b) L H : ℝ) / 2 ^ P := by
  have hm := m_pos s b hs hb
  unfold Retained.edgeMixedUp wMixed
  rw [cast_m s b]
  apply div_le_divUp P _ _ _ hm
  push_cast
  rw [add_mul]
  apply add_le_add
  · apply sqrt_term P _ 2 two_pos
    push_cast [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 1 ≤ d + L)]
    ring
  · have hb1 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have hLsq : (L : ℝ) * Real.sqrt ((b : ℝ) - 1) = Real.sqrt ((L : ℝ) * L * ((b : ℝ) - 1)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    rw [hLsq]
    apply sqrt_term P _ 1 one_pos
    push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
    ring

theorem heavy_le (L H : ℕ) (hL : 2 ≤ L) :
    Retained.edgeHeavyPair d ((s : ℝ) * b) b L H (L + H) ≤
      (wHeavy P b (s * b) L H : ℝ) / 2 ^ P := by
  have hm := m_pos s b hs hb
  unfold Retained.edgeHeavyPair wHeavy
  rw [cast_m s b]
  apply div_le_divUp P _ _ _ hm
  apply sqrt_term P _ 2 two_pos
  push_cast [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 1 ≤ L + H)]
  ring

theorem within_le (L H : ℕ) :
    Retained.edgeWithinGrade d ((s : ℝ) * b) b L H (L + H) ≤
      (wWithin P d b (s * b) L H : ℝ) / 2 ^ P := by
  have hm := m_pos s b hs hb
  unfold Retained.edgeWithinGrade wWithin
  rw [cast_m s b]
  apply div_le_divUp P _ _ _ hm
  push_cast
  rw [add_mul]
  apply add_le_add
  · apply sqrt_term P _ 1 one_pos; push_cast; ring
  · apply sqrt_term P _ 1 one_pos; push_cast; ring

theorem forward_le (x y : ℕ × ℕ) :
    Retained.forward d ((s : ℝ) * b) b x y ≤ (fwdUp P d s b x y : ℝ) / 2 ^ P := by
  unfold Retained.forward fwdUp
  push_cast
  simp only [add_div]
  gcongr
  · split_ifs
    · exact light_le P d s b hd hs hb _
    · simp
  · split_ifs with h
    · exact mixed_le P d s b hd hs hb _ _ h.1
    · simp
  · split_ifs with h
    · exact heavy_le P d s b hd hs hb _ _ h.1
    · simp
  · split_ifs
    · exact within_le P d s b hd hs hb _ _
    · simp

theorem J_le (q : ℕ) (i j : Retained.State q) :
    Retained.J d s b q i j ≤ (Jup P d s b i.val j.val : ℝ) / 2 ^ P := by
  unfold Retained.J Jup
  push_cast
  simp only [add_div]
  gcongr
  · by_cases h : i = j
    · subst h; simp only [if_true]; exact diag_le P d s b hd hs hb _ _
    · have h' : ¬ i.val = j.val := fun e => h (Subtype.ext e)
      simp [h, h']
  · exact forward_le P d s b hd hs hb _ _
  · exact forward_le P d s b hd hs hb _ _

end Entries

/-! ## Lookup tables -/

theorem get_map (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (x : ℕ × ℕ) (hx : x ∈ l) :
    get (l.map fun y => (y, f y)) x = f x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases h : x = a
    · subst h; simp [get, List.lookup]
    · have hx' : x ∈ l := by simpa [h] using hx
      have hb' : (x == a) = false := by simpa using h
      have := ih hx'
      simp only [get] at this ⊢
      simp only [List.map_cons, List.lookup, hb']
      exact this

theorem mem_stList {q : ℕ} {x : ℕ × ℕ} (hx : x ∈ Retained.Iq q) : x ∈ stList q := by
  obtain ⟨L, H⟩ := x
  rw [Retained.mem_Iq_mod] at hx
  simp only [stList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨L / 2, by omega, H, by omega, by omega, rfl⟩

/-! ## The iteration dominates `J^t e₀` -/

section Iteration

variable (P d s b q : ℕ) (hd : 1 ≤ d) (hs : 0 < s) (hb : 2 ≤ b)
include hd hs hb

/-- `J^t e₀`. -/
noncomputable def xs (t : ℕ) : Retained.State q → ℝ :=
  ((Retained.J d s b q) ^ t) *ᵥ Pi.single (Retained.vacuum q) (1 : ℝ)

omit hd hs hb in
theorem xs_succ (t : ℕ) : xs d s b q (t + 1) = Retained.J d s b q *ᵥ xs d s b q t := by
  unfold xs
  rw [pow_succ', ← Matrix.mulVec_mulVec]

theorem xs_nonneg (t : ℕ) (i : Retained.State q) : 0 ≤ xs d s b q t i := by
  induction t generalizing i with
  | zero =>
    unfold xs
    simp only [pow_zero, Matrix.one_mulVec]
    by_cases h : i = Retained.vacuum q
    · subst h; simp
    · simp [Pi.single_apply, h]
  | succ t ih =>
    rw [xs_succ]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Retained.J_nonneg hd hs hb i j) (ih j)

theorem xs_le (t : ℕ) (i : Retained.State q) :
    xs d s b q t i ≤ (get (iter P d s b q t) i.val : ℝ) / 2 ^ P := by
  induction t generalizing i with
  | zero =>
    unfold xs
    simp only [pow_zero, Matrix.one_mulVec, iter]
    by_cases h : i = Retained.vacuum q
    · subst h
      simp [get, List.lookup, Retained.vacuum]
    · have h' : ¬ i.val = (0, 0) := fun e => h (Subtype.ext e)
      have hb' : (i.val == (0, 0)) = false := by simpa using h'
      have hl : get [((0, 0), 2 ^ P)] i.val = 0 := by
        simp only [get, List.lookup, hb', Option.getD_none]
      rw [hl, Pi.single_eq_of_ne h]
      simp
  | succ t ih =>
    rw [xs_succ]
    have hP := two_pow_pos' P
    have hmem := mem_stList i.property
    rw [iter, get_map _ _ _ hmem]
    set v := get (iter P d s b q t)
    calc (Retained.J d s b q *ᵥ xs d s b q t) i
        = ∑ j, Retained.J d s b q i j * xs d s b q t j := rfl
      _ ≤ ∑ j : Retained.State q, ((Jup P d s b i.val j.val : ℝ) / 2 ^ P) *
            ((v j.val : ℝ) / 2 ^ P) := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul (J_le P d s b hd hs hb q i j) (ih j)
            (xs_nonneg d s b q hd hs hb t j) (by positivity)
      _ = (∑ y ∈ Retained.Iq q, ((Jup P d s b i.val y * v y : ℕ) : ℝ)) / 2 ^ P / 2 ^ P := by
          rw [Finset.sum_div, Finset.sum_div]
          rw [← Finset.sum_coe_sort (Retained.Iq q)]
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          ring
      _ ≤ (step P d s b q v i.val : ℝ) / 2 ^ P := by
          unfold step
          apply div_le_div_of_nonneg_right _ hP.le
          rw [div_le_iff₀ hP]
          rw [← Nat.cast_sum]
          exact_mod_cast le_divUp_mul _ (2 ^ P) (by positivity)

end Iteration

/-! ## Soundness -/

theorem check_sound {d s b q P δn δd εn εd : ℕ} (hd : 1 ≤ d) (hs : 0 < s) (hb : 2 ≤ b)
    (hδd : 0 < δd) (hεd : 0 < εd)
    (hc : check P d s b q δn δd εn εd = true) :
    MainTheorem.RetainedProbabilityCertificate d s b q ((δn : ℝ) / δd)
      (((εn : ℝ) / εd)) := by
  unfold MainTheorem.RetainedProbabilityCertificate
  unfold check at hc
  have hc' := of_decide_eq_true hc
  set v := get (iter P d s b q q)
  have hP := two_pow_pos' P
  have hE : Retained.energy d s b q ≤
      (∑ x ∈ Retained.Iq q, ((v x ^ 2 : ℕ) : ℝ)) / 4 ^ P := by
    unfold Retained.energy
    have h4 : ((4 : ℝ) ^ P) = (2 ^ P) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Finset.sum_div, ← Finset.sum_coe_sort (Retained.Iq q)]
    apply Finset.sum_le_sum
    intro i _
    have h1 := xs_le P d s b q hd hs hb q i
    have h0 := xs_nonneg d s b q hd hs hb q i
    unfold xs at h1 h0
    rw [h4]
    push_cast
    rw [← div_pow]
    exact pow_le_pow_left₀ h0 h1 2
  have hδd' : (0 : ℝ) < δd := by exact_mod_cast hδd
  have hεd' : (0 : ℝ) < εd := by exact_mod_cast hεd
  have h4P : (0 : ℝ) < 4 ^ P := by positivity
  have hcR : (d : ℝ) * (∑ x ∈ Retained.Iq q, ((v x ^ 2 : ℕ) : ℝ)) * δd * (εd : ℝ) ^ (2 * q) ≤
      (δn : ℝ) * (εn : ℝ) ^ (2 * q) * 4 ^ P := by
    rw [← Nat.cast_sum]; exact_mod_cast hc'
  calc (d : ℝ) * Retained.energy d s b q
      ≤ (d : ℝ) * ((∑ x ∈ Retained.Iq q, ((v x ^ 2 : ℕ) : ℝ)) / 4 ^ P) :=
        mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg d)
    _ ≤ (δn : ℝ) / δd * ((εn : ℝ) / εd) ^ (2 * q) := by
        rw [div_pow, mul_div_assoc', div_mul_div_comm, div_le_div_iff₀ h4P (by positivity)]
        nlinarith [hcR]

/-- **Instance-specific SparseStack theorem.** For the given `(s, b, q)`, if the kernel-checked
certificate passes, the actual signed-bucket sketch with `s` blocks of `b` buckets fails to be an
`ε`-subspace embedding for the fixed frame `F` with probability at most `δ`. -/
theorem certified_sparseStack {n d s b q P δn δd εn εd : ℕ} (F : Frame n d)
    (hd : 1 ≤ d) (hs : 0 < s) (hb : 2 ≤ b) (hq : 0 < q)
    (hδd : 0 < δd) (hεd : 0 < εd) (hεn : 0 < εn)
    (hc : check P d s b q δn δd εn εd = true) :
    ((rawSampleLaw s b n (lt_of_lt_of_le (by decide : 0 < 2) hb)).prob
      {z | (εn : ℝ) / εd ≤ ‖gramError F (toSample z)‖} ≤ (δn : ℝ) / δd) ∧
    (1 - (δn : ℝ) / δd ≤
      (rawSampleLaw s b n (lt_of_lt_of_le (by decide : 0 < 2) hb)).prob
        {z | MatrixTail.IsSparseStackOSE F (toSample z) ((εn : ℝ) / εd)}) :=
  MainTheorem.sparseStack_of_retainedSectorInput hd hs hb hq F (by positivity)
    (FullTheorem.retained_sector_input hd hs hb F q) (check_sound hd hs hb hδd hεd hc)

end SparseStackCert
