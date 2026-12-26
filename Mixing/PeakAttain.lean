module

public import Mixing.PairDistance

@[expose] public section

noncomputable section
namespace Mixing

theorem peak_attained {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (f : ℝ → ℝ)
    (pos : 0 < f (1/2)) (dom : ∀ p ∈ probs, f p ≤ uM t z p)
    (cont : ∀ p ∈ probs, ContinuousAt f p) :
    ∃ p ∈ probs, f p = peak f := by
  let K := 8*z^2/t^2
  have kp : 0 < K := by unfold K; positivity
  have small (p : ℝ) (hp : p ∈ probs) : f p ≤ K*p := by
    have a : 0 < p := hp.1
    have b : 0 < 1-p := by linarith [hp.2]
    let u := (1-p)*t/(p*z)
    have up : 0 < u := by unfold u; positivity
    have e : u/2 ≤ Real.exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
    have s : (u/2)^2 ≤ Real.exp u := by
      convert pow_le_pow_left₀ (by positivity) e 2 using 1
      rw [sq, ← Real.exp_add, add_halves]
    apply (dom p hp).trans
    unfold uM
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) s) ?_
    unfold u K
    field_simp
    linarith [hp.2]
  let δ := f (1/2) / K
  have dp : 0 < δ := div_pos pos kp
  have d2 : δ ≤ 1/2 := (div_le_iff₀ kp).mpr (by
    rw [mul_comm]
    exact small _ ⟨by norm_num,le_rfl⟩)
  have sub : Set.Icc δ (1/2) ⊆ probs := fun _ h => ⟨dp.trans_le h.1, h.2⟩
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr d2)
    (show ContinuousOn f _ from fun a ha => (cont a (sub ha)).continuousWithinAt)
  refine ⟨p, sub hp, le_antisymm (envelope ht hz f dom p (sub hp)) ?_⟩
  refine csSup_le ⟨_, p, sub hp, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  rcases le_total δ a with h|h
  · exact hmax ⟨h, ha.2⟩
  · refine (small a ha).trans (le_trans ?_ (hmax (show (1/2:ℝ) ∈ Set.Icc δ (1/2) from ⟨d2,le_rfl⟩)))
    linarith [(le_div_iff₀ kp).mp h]

theorem peak_profiles {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    (∃ p ∈ probs, uM t z p = peak (uM t z)) ∧
    (∃ p ∈ probs, uh t z p = peak (uh t z)) ∧
    (∃ p ∈ probs, uT t z p = peak (uT t z)) ∧
    (∃ p ∈ probs, dh t z p = peak (dh t z)) ∧
    (∃ p ∈ probs, dT t z p = peak (dT t z)) := by
  have hdom (p : ℝ) (hp : p ∈ probs) : uh t z p ≤ uM t z p ∧ uT t z p ≤ uh t z p ∧
      dh t z p ≤ uh t z p ∧ dT t z p ≤ uT t z p := by
    have a : 0 < p := hp.1
    have b : 0 < 1-p := by linarith [hp.2]
    have rat : 1-p ≤ (1-p)/p := (le_div_iff₀ a).mpr (by nlinarith [hp.2])
    refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by nlinarith) (mul_pos a hz).le)) (by positivity),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity),
      mul_le_mul_of_nonneg_right rat (Real.exp_pos _).le, mul_le_mul_of_nonneg_right rat
      (Real.exp_pos _).le⟩
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht.le (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith) hz.le)
  refine ⟨peak_attained ht hz (uM t z) ?_ (fun _ _ => le_rfl) ?_,
    peak_attained ht hz (uh t z) ?_ (fun p hp => (hdom p hp).1) ?_,
    peak_attained ht hz (uT t z) ?_ (fun p hp => (hdom p hp).2.1.trans (hdom p hp).1) ?_,
    peak_attained ht hz (dh t z) ?_ (fun p hp => (hdom p hp).2.2.1.trans (hdom p hp).1) ?_,
    peak_attained ht hz (dT t z) ?_ (fun p hp => (hdom p hp).2.2.2.trans
      ((hdom p hp).2.1.trans (hdom p hp).1)) ?_⟩
  all_goals first
    | (intro p hp
       have a : 0 < p := hp.1
       have b : 0 < 1-p := by linarith [hp.2]
       first | unfold uM | unfold uh | unfold uT | unfold dh | unfold dT
       fun_prop (disch := positivity))
    | (norm_num [uM, uh, uT, dh, dT] <;> positivity)
end Mixing
