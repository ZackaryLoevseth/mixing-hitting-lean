module

public import Mixing.CommuteMoments

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem variation_T (C : Chain) (t : ℝ) (ht : aT*C.T ≤ t) :
    C.d t ≤ peak (dT t C.T) := by
  apply C.test_bound
  intro F hf x hx
  let c := C.coeff F
  let a := fun j => c j * C.q t j
  let g := C.synth a
  let m := g x
  let b := 1-C.R.E F
  have zero : 0 ≤ peak (dT t C.T) := by
    simpa using commuteProfile (v := 4) (r := 0) C.times.pos ht le_rfl (by norm_num)
  change m ≤ _
  by_cases mp : 0 < m
  · obtain ⟨y, _, hy⟩ := exists_min_image univ g univ_nonempty
    let n := -g y
    let B := ∑ j ∈ C.modes, (a j)^2
    let E := ∑ j ∈ C.modes, (a j)^2 * C.l j
    have avg : C.R.E g = 0 := C.expansion.mean _
    have bn : 0 ≤ b := sub_nonneg.mpr ((C.R.E_mono (g := fun _ => 1)
      (fun z => (hf z).2)).trans_eq (C.R.E_const _))
    have nn : 0 ≤ n := by
      have low := C.R.E_mono (f := fun _ => g y) (g := g) (fun z => hy z (mem_univ _))
      rw [C.R.E_const, avg] at low
      exact neg_nonneg.mpr low
    have bp : 0 < B := by
      have hp : ∃ j ∈ C.modes, a j ≠ 0 := by
        by_contra! h
        exact mp.ne' (sum_eq_zero fun j hj => by rw [h j hj, zero_mul])
      obtain ⟨j, hj, hj'⟩ := hp
      exact sum_pos' (fun i _ => sq_nonneg _) ⟨j, hj, sq_pos_of_ne_zero hj'⟩
    have hmn : B ≤ m*n := by
      have h : 0 ≤ C.R.E (fun z => m*n + (m-n)*g z - (g z)^2) := by
        apply C.R.E_nonneg
        intro z
        have maxz : g z ≤ m := hx z
        have minz : -n ≤ g z := by simpa [n] using hy z (mem_univ z)
        linarith only [mul_nonneg (sub_nonneg.mpr maxz) (sub_nonneg.mpr minz)]
      rw [C.R.E_sub, C.R.E_add, C.R.E_const, C.R.E_smul, avg, mul_zero, add_zero,
        show C.R.E (fun z => (g z)^2) = B from C.expansion.norm _] at h
      exact sub_nonneg.mp h
    have hbn : ∑ j ∈ C.modes, c j * C.q t j * c j ≤ b*n := by
      have h : 0 ≤ C.R.E (fun z => n + g z - (n*F z + g z * F z)) := by
        apply C.R.E_nonneg
        intro z
        have minz : -n ≤ g z := by simpa [n] using hy z (mem_univ z)
        linarith only [mul_nonneg (sub_nonneg.mpr minz) (sub_nonneg.mpr (hf z).2)]
      rw [C.R.E_sub, C.R.E_add, C.R.E_const, avg, C.R.E_add, C.R.E_smul,
        show C.R.E (fun z => g z * F z) = ∑ j ∈ C.modes, c j * C.q t j * c j
          from C.expansion.dual a F] at h
      unfold b
      linarith
    have osc : (m+n)^2 ≤ E*C.T := by
      rw [show m+n = g x - g y by rfl]
      exact (C.times.osc g x y).trans_eq (congrArg (· * C.T) (C.synth_energy a))
    obtain ⟨v, hv, ev, h₁, h₂⟩ := C.moments t c B E rfl rfl bp
    let q := Real.exp (-v*(t/C.T))
    have qp : 0 < q := Real.exp_pos _
    have hn : B ≤ q*(b*n) := h₁.trans (mul_le_mul_of_nonneg_left hbn qp.le)
    have ha : B ≤ q^2*((1-b)*b) := by
      unfold b
      rw [sub_sub_cancel]
      exact h₂.trans (mul_le_mul_of_nonneg_left (C.test_variance F hf) (sq_nonneg q))
    have e : (m/q)*q = m := div_mul_cancel₀ _ qp.ne'
    refine e.symm.le.trans (commuteProfile C.times.pos ht hv ?_)
    intro hr
    apply excursion (n := n/q) (B := B/q^2) (b := b) hr (div_nonneg nn qp.le)
      (by linarith)
    · field_simp
      exact hmn
    · field_simp
      linarith only [hn]
    · field_simp
      linarith only [ha]
    · rw [ev] at osc
      rw [← add_div, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right osc (sq_nonneg q)
  · exact (le_of_not_gt mp).trans zero
end Mixing
