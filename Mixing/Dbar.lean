module

public import Mixing.Separation

@[expose] public section

noncomputable section
open Finset
namespace Mixing

/-- Use the sign of the set, 2·1_A − 1, against a centered difference of densities. -/
theorem dbar : DbarBound := by
  intro C t ht
  refine ciSup_le fun x => ciSup_le fun y => ciSup_le fun A => ?_
  let a : C.V → ℝ := fun j => C.q t j * (C.f j x - C.f j y)
  let w := C.synth a
  have dens (z : C.V) : C.R.pi z * w z = C.P t x z - C.P t y z := by
    have h : C.P t x z / C.pi z - C.P t y z / C.pi z = w z := by
      rw [C.kernel, C.kernel, add_sub_add_left_eq_sub]
      unfold w a Chain.synth
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [← sub_div, div_eq_iff (C.R.pi_pos z).ne'] at h
    exact (mul_comm _ _).trans h.symm
  let g : C.V → ℝ := fun z => if z ∈ A then w z else -w z
  have eg : C.R.E g = 2 * ((∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.P t y z) := by
    have hz : C.R.E w = 0 := C.expansion.mean _
    have eq : C.R.E g + C.R.E w = 2 * ((∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.P t y z) := by
      rw [← C.R.E_add, ← sum_sub_distrib, mul_sum]
      unfold Coal.Rev.E
      rw [← sum_subset (subset_univ A) (fun z _ hn => by simp [g, hn])]
      refine sum_congr rfl fun z hz' => ?_
      simp only [g, ite_eq_left hz']
      linarith [dens z]
    rwa [hz, add_zero] at eq
  have v := C.R.sq_E_mul_le (h := fun _ => 1) (fun _ => zero_lt_one) g
  have gs (z : C.V) : (g z)^2 = (w z)^2 := by unfold g; split <;> ring
  simp only [C.R.E_const, gs, one_mul, div_one, eg, w, C.expansion.norm] at v
  have ev (j : C.V) : (a j)^2 = C.q (2*t) j * (C.f j x - C.f j y)^2 := by
    unfold a Chain.q
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  simp_rw [ev] at v
  have b := v.trans (C.decay (2*t) (by linarith) x y)
  rw [show Real.exp (-4*(2*t)/C.T) = Real.exp (-4*t/C.T)^2 by
    rw [sq, ← Real.exp_add]; congr 1; ring] at b
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith) (Real.exp_pos _).le

theorem theorem_1_5 : Theorem_1_5 := ⟨separation, dbar⟩
end Mixing
