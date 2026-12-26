module

public import Mixing.Weights

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- Select a mode from the weighted sum. Positive k rules out empty support. -/
theorem choose_mode (t : ℝ) (x : C.V) (hk : 0 < C.k t x) (g : C.V → ℝ) (b : ℝ)
    (h : ∑ j ∈ C.modes, (C.f j x) ^ 2 * g j ≤ C.k t x * b) :
    ∃ j ∈ C.modes, g j ≤ C.q t j * b := by
  by_contra! bad
  unfold k at hk h
  rw [sum_mul] at h
  have pos : ∃ j ∈ C.modes, 0 < (C.f j x)^2 * C.q t j := by
    by_contra! nn
    exact (not_le.mpr hk) (sum_nonpos nn)
  obtain ⟨j, hj, hp⟩ := pos
  have hp' : 0 < (C.f j x)^2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro e
    rw [← e, zero_mul] at hp
    exact lt_irrefl _ hp
  apply (not_lt.mpr h)
  apply sum_lt_sum
  · intro i hi
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bad i hi).le (sq_nonneg _)
  · exact ⟨j, hj, by rw [mul_assoc]; exact mul_lt_mul_of_pos_left (bad j hj) hp'⟩

end Mixing.Chain
