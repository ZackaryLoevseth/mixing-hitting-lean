module

public import Mixing.MixMinimum

@[expose] public section

noncomputable section
namespace Mixing

theorem log_cut {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) (cut : ε ≤ s*Real.exp (-s)) :
    s ≤ Real.log (s/ε) := by
  rw [Real.le_log_iff_exp_le (div_pos hs he), le_div_iff₀ he]
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at cut
  linarith

theorem corollary_1_8 : Corollary_1_8 := by
  intro ε he
  refine ⟨?_, ?_, ?_⟩
  · intro cut
    have e : (1/2)/ε = 1/(2*ε) := by ring
    have lc := log_cut (by norm_num : (0:ℝ) < 1/2) he cut
    rw [e] at lc
    apply optimal_d
    · intro C
      have hm : 0 < C.M := by linarith [C.times.pos, C.times.mean]
      have late := mul_le_mul_of_nonneg_right lc hm.le
      refine ⟨by linarith, (variation_M C _ (by linarith)).trans ?_⟩
      rw [neg_div, mul_div_cancel_right₀ _ hm.ne', profile_iff (by norm_num) he, e]
    · intro b hb
      have scale : ∀ C, Two C (1/2) (1/1) → C.M = 1 := by
        intro C hC
        rw [(two_state_formula.2 C _ _ hC).2.1]
        norm_num
      have l := two_lower ⟨by norm_num,le_rfl⟩ (by norm_num : (0:ℝ) < 1) he Chain.M scale hb
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num, e, one_mul] at l
      exact l
  · intro cut
    refine profile_optimal Chain.h (fun p => p) ε ah he
      (fun C => by linarith [C.times.pos, C.times.hit]) ah_pos ?_ ?_ ?_ ?_
    · intro p hp
      exact ⟨hp.1, by linarith [hp.2]⟩
    · intro p hp C hC
      have pp : 0 < p := hp.1
      rw [(two_state_formula.2 C _ _ hC).2.2.1]
      field_simp
    · have root := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
      have lb : 1/2 ≤ phi := by unfold phi; nlinarith [Real.sqrt_nonneg 5]
      have ub : phi < 1 := by unfold phi; nlinarith
      have eq : ah = (1-phi)*phi := by unfold ah phi; linarith
      refine ⟨1-phi, ⟨by linarith,by linarith⟩, ?_⟩
      rw [sub_sub_cancel, eq]
      exact mul_le_mul_of_nonneg_left (log_cut (by linarith) he cut) (by linarith)
    · intro C t late
      apply (variation_h C t late).trans_eq
      congr 1
      funext p
      unfold dh
      congr 2
      ring
  · intro cut
    refine profile_optimal Chain.T (fun p => p*(1-p)) ε aT he
      (fun C => C.times.pos) aT_pos ?_ ?_ ?_ ?_
    · intro p hp
      have pp : 0 < p := hp.1
      exact ⟨mul_pos pp (by linarith [hp.2]), by nlinarith [hp.2]⟩
    · intro p hp C hC
      have pp : 0 < p := hp.1
      have py : 0 < 1-p := by linarith [hp.2]
      rw [(two_state_formula.2 C _ _ hC).2.2.2.1]
      field_simp
    · let s := (Real.sqrt 2)⁻¹
      have root := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      have eqs : s = Real.sqrt 2/2 := by
        unfold s
        field_simp
        linarith
      have sqs : s^2 = 1/2 := by rw [eqs]; linarith
      have sp : 0 < s := by unfold s; positivity
      have lb : 1/2 ≤ s := by nlinarith
      have ub : s < 1 := by nlinarith
      have eq : aT = (1-s)*s*s := by
        unfold aT
        linarith [congrArg (· * s) sqs]
      refine ⟨1-s, ⟨by linarith, by linarith⟩, ?_⟩
      rw [sub_sub_cancel, eq]
      exact mul_le_mul_of_nonneg_left (log_cut sp he cut) (mul_nonneg (by linarith) sp.le)
    · intro C t late
      apply (variation_T C t late).trans_eq
      congr 1
      funext p
      unfold dT
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
end Mixing
