module

public import Mathlib

/-!
# Strassen's 2×2 scheme

Seven products of linear forms compute the four entries of a 2×2 matrix product over any
commutative ring. This file is the first sanity check of the project's Lean setup and of the
CI axiom audit.
-/

@[expose] public section

namespace EfficientAlgorithm.Strassen

variable {R : Type*} [CommRing R]

/-- The seven Strassen products for `A = [[a₁₁, a₁₂], [a₂₁, a₂₂]]`
and `B = [[b₁₁, b₁₂], [b₂₁, b₂₂]]`. -/
def products (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : R) : Fin 7 → R
  | 0 => (a₁₁ + a₂₂) * (b₁₁ + b₂₂)
  | 1 => (a₂₁ + a₂₂) * b₁₁
  | 2 => a₁₁ * (b₁₂ - b₂₂)
  | 3 => a₂₂ * (b₂₁ - b₁₁)
  | 4 => (a₁₁ + a₁₂) * b₂₂
  | 5 => (a₂₁ - a₁₁) * (b₁₁ + b₁₂)
  | 6 => (a₁₂ - a₂₂) * (b₂₁ + b₂₂)

/-- Strassen's scheme agrees with the ordinary matrix product. -/
theorem mul_eq (A B : Matrix (Fin 2) (Fin 2) R) :
    let m := products (A 0 0) (A 0 1) (A 1 0) (A 1 1) (B 0 0) (B 0 1) (B 1 0) (B 1 1)
    A * B = !![m 0 + m 3 - m 4 + m 6, m 2 + m 4;
               m 1 + m 3,             m 0 - m 1 + m 2 + m 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [products, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end EfficientAlgorithm.Strassen

end
