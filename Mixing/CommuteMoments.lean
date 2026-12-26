module

public import Mixing.Tests
public import Mixing.CommuteScalar

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- Use the energy divided by the variance. Two exponential tangent bounds
replace the log-concavity argument in section 6. -/
theorem moments (t : ℝ) (c : C.V → ℝ) (B E : ℝ)
    (hb : B = ∑ j ∈ C.modes, (c j * C.q t j)^2)
    (he : E = ∑ j ∈ C.modes, (c j * C.q t j)^2 * C.l j) (bp : 0 < B) :
    ∃ v : ℝ, 4 ≤ v ∧ E*C.T = v*B ∧
      B ≤ Real.exp (-v*(t/C.T)) * (∑ j ∈ C.modes, c j * C.q t j * c j) ∧
      B ≤ Real.exp (-v*(t/C.T))^2 * (∑ j ∈ C.modes, (c j)^2) := by
  let v := E*C.T/B
  let q := Real.exp (-v*(t/C.T))
  have hT := C.times.pos
  have ev : v*B = E*C.T := div_mul_cancel₀ _ bp.ne'
  have ge : 4 ≤ v := by
    apply le_of_mul_le_mul_right _ bp
    rw [ev, hb, he, mul_sum, sum_mul]
    refine sum_le_sum fun j hj => ?_
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hT).mp (C.gap j hj).1)
      (sq_nonneg (c j * C.q t j))]
  have tangent (k : ℝ) :
      B ≤ ∑ j ∈ C.modes, (c j * C.q t j)^2 *
        Real.exp (k * (C.l j*t - v*(t/C.T))) := by
    calc
      B = B + k * (E*t - B*(v*(t/C.T))) := by
        have d : E*t = B*(v*(t/C.T)) := by field_simp; linarith only [congrArg (· * t) ev]
        rw [d, sub_self, mul_zero, add_zero]
      _ = ∑ j ∈ C.modes, (c j * C.q t j)^2 * (k * (C.l j*t - v*(t/C.T)) + 1) := by
        rw [hb, he, sum_mul, sum_mul, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp _) (sq_nonneg _)
  refine ⟨v, ge, ev.symm, (tangent 1).trans_eq ?_, (tangent 2).trans_eq ?_⟩
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have d : C.q t j * Real.exp (1 * (C.l j*t - v*(t/C.T))) = q := by
      unfold Chain.q q
      rw [← Real.exp_add]
      congr 1
      ring
    change _ = q * _
    rw [← d]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have d : C.q t j ^ 2 * Real.exp (2 * (C.l j*t - v*(t/C.T))) = q ^ 2 := by
      unfold Chain.q q
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    change _ = q^2 * _
    rw [← d]
    ring
end Mixing.Chain
