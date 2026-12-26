module

public import Mixing.Dbar

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

def k (t : ℝ) (x : C.V) := ∑ j ∈ C.modes, (C.f j x)^2 * C.q t j
def amp (t : ℝ) (x j : C.V) := C.q t j * C.f j x

/-- A maximizing diagonal controls the absolute value at every pair. -/
theorem diagonal_max (t : ℝ) : ∃ x : C.V,
    C.u t ≤ C.k t x ∧ ∀ y, C.synth (C.amp t x) y ≤ C.k t x := by
  obtain ⟨x, _, hm⟩ := exists_max_image univ (C.k t) univ_nonempty
  have bound (y z : C.V) : |C.synth (C.amp t y) z| ≤ C.k t x := by
    have h : |C.synth (C.amp t y) z| ≤ (C.k t y + C.k t z)/2 := by
      unfold synth amp k
      rw [← sum_add_distrib, sum_div]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j _ => ?_
      have hq : 0 ≤ C.q t j := (Real.exp_pos _).le
      apply abs_le.mpr
      constructor
      · linarith [mul_nonneg hq (sq_nonneg (C.f j y + C.f j z))]
      · linarith [mul_nonneg hq (sq_nonneg (C.f j y - C.f j z))]
    linarith [hm y (mem_univ _), hm z (mem_univ _)]
  refine ⟨x, ciSup_le fun y => ciSup_le fun z => ?_,
    fun y => (le_abs_self _).trans (bound x y)⟩
  rw [C.kernel, add_sub_cancel_left]
  exact bound y z

end Mixing.Chain
