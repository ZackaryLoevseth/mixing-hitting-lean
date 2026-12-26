module

public import Mixing.HitSquare

@[expose] public section

noncomputable section
namespace Mixing

theorem variation_h_large (C : Chain) (t : ℝ) (ht : C.h / 2 ≤ t) :
    C.d t ≤ 1/2 * Real.exp (-2*t/C.h) := by
  have hh : 0 < C.h := by linarith [C.times.pos, C.times.hit]
  apply variation_L2 C t _ (Real.exp_pos _).le
  apply (uniform_h C (2*t) (by linarith)).trans
  refine csSup_le ⟨_, 1/2, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp0 : 0 < p := hp.1
  have h := rate_max (show 1 ≤ 2*t/C.h by rw [le_div_iff₀ hh]; linarith)
    (show 1 ≤ (1-p)/p by rw [le_div_iff₀ hp0]; linarith [hp.2])
  rw [sq, ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (Real.exp_pos _).le h)
  rw [mul_assoc, ← Real.exp_add]
  unfold uh
  congr 2
  field_simp
  ring

theorem variation_h (C : Chain) (t : ℝ) (ht : ah*C.h ≤ t) :
    C.d t ≤ peak (dh t C.h) := by
  have hh : 0 < C.h := by linarith [C.times.pos, C.times.hit]
  let φ := (Real.sqrt 5 - 1)/2
  have root : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have lb : 1/2 ≤ φ := by unfold φ; nlinarith [Real.sqrt_nonneg 5]
  have eq : φ^2 + φ = 1 := by unfold φ; linarith
  have rel : ah*φ = (1-φ)^2 := by unfold φ ah; linarith
  have tp : 0 < t := lt_of_lt_of_le (mul_pos (by unfold ah; nlinarith [Real.sqrt_nonneg 5]) hh) ht
  have env : ∀ p ∈ probs, dh t C.h p ≤ peak (dh t C.h) := by
    apply profile_le
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1-p := by linarith [hp.2]
    exact (mul_le_of_le_one_right hp1.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))).trans (by linarith)
  rcases le_total (C.h / 2) t with h|h
  · refine (variation_h_large C t h).trans (le_trans (le_of_eq ?_) (env (1/2) ⟨by norm_num, le_rfl⟩))
    unfold dh
    norm_num
    field_simp
  let f := fun r : ℝ => t*r-(1-r)^2*C.h
  have h₁ : f (1/2) ≤ 0 := by unfold f; linarith
  have h₂ : 0 ≤ f φ := by
    unfold f
    rw [← rel]
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ φ by linarith)]
  obtain ⟨r, ⟨hr,hr'⟩, hz⟩ := intermediate_value_Icc lb
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h₁,h₂⟩)
  have rr : r^2+r ≤ 1 := by nlinarith
  refine (variation_h_inner C t (1-r) r rfl hr rr (sub_eq_zero.mp hz)).trans ?_
  refine le_trans (le_of_eq ?_) (env (1-r) ⟨by nlinarith, by linarith⟩)
  rw [dh, sub_sub_cancel]

theorem theorem_1_6 : Theorem_1_6 :=
  fun C t => ⟨variation_M C t, variation_h C t, variation_T C t⟩
end Mixing
