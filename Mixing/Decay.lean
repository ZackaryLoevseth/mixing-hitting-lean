module

public import Mixing.Green

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- The common squared-difference bound used at t and 2t in Theorem 1.5. -/
theorem decay (t : ℝ) (ht : C.T / 4 ≤ t) (x y : C.V) :
    (∑ j ∈ C.modes, C.q t j * (C.f j x - C.f j y)^2) ≤
      4 * Real.exp (-4 * t / C.T) := by
  let a := 4 / C.T
  have hT := C.times.pos
  have ha : 0 < a := by unfold a; positivity
  have at1 : 1 ≤ a * t := by
    unfold a
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    linarith
  have mono (j : C.V) (hj : j ∈ C.modes) :
      C.l j * C.q t j ≤ a * Real.exp (-4 * t / C.T) := by
    have hj' : a ≤ C.l j := (C.gap j hj).1
    have m : C.l j ≤ a * Real.exp ((C.l j - a)*t) := by
      have m1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((C.l j - a)*t)) ha.le
      have m2 := mul_le_mul_of_nonneg_left at1 (sub_nonneg.mpr hj')
      linarith
    unfold q
    refine (mul_le_mul_of_nonneg_right m (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    unfold a
    congr 2
    ring
  calc
    _ ≤ ∑ j ∈ C.modes, a * Real.exp (-4 * t / C.T) * ((C.f j x - C.f j y)^2 / C.l j) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_div_assoc, le_div_iff₀ (C.modeFacts.pos j hj)]
      convert mul_le_mul_of_nonneg_right (mono j hj) (sq_nonneg (C.f j x - C.f j y)) using 1
      ring
    _ = a * Real.exp (-4 * t / C.T) * (C.H x y + C.H y x) := by
      rw [← mul_sum, C.greenFacts.commute]
    _ ≤ a * Real.exp (-4 * t / C.T) * C.T :=
      mul_le_mul_of_nonneg_left (C.times.commute x y) (by positivity)
    _ = _ := by unfold a; field_simp

end Mixing.Chain
