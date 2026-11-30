import SparseStackCert.Sound

/-!
# Certified instances

Each instance is a kernel-checked `check` (no `native_decide`) and the resulting tail theorem.
Parameters: subspace dimension `d`, distortion `ε`, failure probability `δ`; `s` blocks of `b`
buckets, so `m = s b` sketch rows; moment order `q`; fixed-point precision `P` bits.
-/

namespace SparseStackCert

open SparseFock ParsevalFrame SparseStackModel SparseStackDistribution
open scoped Matrix.Norms.L2Operator

/-- `d = 100, ε = 1/2, δ = 1/100` with `s = 16, b = 1187` (`m = 18992`, about `190 d`). -/
theorem check_d100_s16 : check 64 100 16 1187 5 1 100 1 2 = true := by decide +kernel

/-- `d = 100, ε = 1/2, δ = 1/100` with `s = 32, b = 301` (`m = 9632`). -/
theorem check_d100_s32 : check 64 100 32 301 6 1 100 1 2 = true := by decide +kernel

/-- `d = 100, ε = 1/2, δ = 1/100` with `s = 128, b = 35` (`m = 4480`, about `45 d`); the
universal prescription of the upstream theorem uses `s = 254, m = 36830`. -/
theorem check_d100_s128 : check 64 100 128 35 9 1 100 1 2 = true := by decide +kernel

theorem sparseStack_d100_s128 {n : ℕ} (F : Frame n 100) :
    (rawSampleLaw 128 35 n (by decide)).prob
      {z | ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ ‖gramError F (toSample z)‖} ≤ ((1 : ℕ) : ℝ) / (100 : ℕ) :=
  (certified_sparseStack F (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) check_d100_s128).1

end SparseStackCert
