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


/-! ### Parameters used by `crates/sketchls` (d = 200, δ = 1/100) -/

/-- `d = 200, ε = 4/5`: `s = 16, b = 742` (`m = 11872`). -/
theorem check_d200_e45_s16 : check 64 200 16 742 5 1 100 4 5 = true := by
  decide +kernel

/-- `d = 200, ε = 4/5`: `s = 32, b = 211` (`m = 6752`). -/
theorem check_d200_e45_s32 : check 64 200 32 211 7 1 100 4 5 = true := by
  decide +kernel

/-- `d = 200, ε = 4/5`: `s = 64, b = 72` (`m = 4608`). -/
theorem check_d200_e45_s64 : check 64 200 64 72 9 1 100 4 5 = true := by
  decide +kernel

/-- `d = 200, ε = 4/5`: `s = 128, b = 28` (`m = 3584`). -/
theorem check_d200_e45_s128 : check 64 200 128 28 12 1 100 4 5 = true := by
  decide +kernel

/-- `d = 200, ε = 1/2`: `s = 32, b = 675` (`m = 21600`). -/
theorem check_d200_e12_s32 : check 64 200 32 675 6 1 100 1 2 = true := by
  decide +kernel

/-- `d = 200, ε = 1/2`: `s = 64, b = 205` (`m = 13120`). -/
theorem check_d200_e12_s64 : check 64 200 64 205 8 1 100 1 2 = true := by
  decide +kernel

/-! ### Power-of-two bucket counts for the seeded hash (`Seeded.lean`), d = 200, δ = 1/100 -/

/-- `d = 200, ε = 4/5`: `s = 8, b = 4096` (`m = 32768`), moment order `q = 5`. -/
theorem check_d200_e45_s8_b4096 : check 64 200 8 4096 5 1 100 4 5 = true := by
  decide +kernel

/-- `d = 200, ε = 4/5`: `s = 16, b = 1024` (`m = 16384`), moment order `q = 6`. -/
theorem check_d200_e45_s16_b1024 : check 64 200 16 1024 6 1 100 4 5 = true := by
  decide +kernel

/-- `d = 200, ε = 4/5`: `s = 32, b = 256` (`m = 8192`), moment order `q = 7`. -/
theorem check_d200_e45_s32_b256 : check 64 200 32 256 7 1 100 4 5 = true := by
  decide +kernel

end SparseStackCert
