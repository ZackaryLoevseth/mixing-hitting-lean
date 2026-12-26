import Mathlib
import Coal.Finite

/-!
Setup test.  If this file builds, then Lean, Mathlib and the package `coalescence` work in this
folder.  Nothing here belongs to the paper.
-/

open Matrix

namespace SetupTest

/-- The exponential of a diagonal matrix is found entry by entry. -/
theorem exp_diagonal_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    NormedSpace.exp (diagonal v) i i = Real.exp (v i) := by
  rw [Matrix.exp_diagonal, diagonal_apply_eq, Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- `x * exp (-x)` is at most `exp (-1)`. -/
theorem mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- The package `coalescence` can be used: an irreducible chain has mean hitting times. -/
theorem exists_hitting_times {V : Type*} [Fintype V] {C : Coal.Rev V} (hC : C.Irreducible) :
    ∃ m, C.IsHit m := by
  classical exact Coal.exists_isHit hC

end SetupTest
