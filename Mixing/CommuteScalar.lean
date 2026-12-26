module

public import Mixing.VariationM

@[expose] public section

noncomputable section
namespace Mixing

/-- Eliminate the lower excursion by clipping it at 1/2. -/
theorem excursion {r n b B v : ℝ} (hr : 1/2 ≤ r) (hn : 0 ≤ n) (hv : 0 ≤ v)
    (h₁ : B ≤ r*n) (h₂ : B ≤ b*n) (h₃ : B ≤ (1-b)*b) (he : (r+n)^2 ≤ v*B) :
    (2*r^2 ≤ 1 → 1 ≤ v*(r*(1-r))) ∧ 4*r*(1+r) ≤ v := by
  let z := min n (1/2)
  have zn : z ≤ n := min_le_left _ _
  have z0 : 0 ≤ z := le_min hn (by norm_num)
  have z2 : z ≤ 1/2 := min_le_right _ _
  have ez : (r+z)^2 ≤ v*B := le_trans (by nlinarith) he
  have bz : B ≤ z*(1-z) := by
    unfold z
    rcases le_total n (1/2) with h|h
    · rw [min_eq_left h]
      rcases le_total b (1-n) with hb|hb
      · nlinarith
      · nlinarith [mul_nonneg (by linarith : 0 ≤ b-(1-n)) (by linarith : 0 ≤ b-n)]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (b-1/2)]
  have rp : 0 < r := by linarith
  have pos : 0 < (r+z)^2 := by positivity
  constructor
  · intro hc
    have p : 0 < r*(1-r) := mul_pos (by linarith) (by nlinarith)
    have cert : B ≤ r*(1-r)*(r+z)^2 := by
      rcases le_total z (1-r) with h|h
      · have rz : B ≤ r*z := by
          rcases le_total n (1/2) with h'|h'
          · simpa only [z, min_eq_left h'] using h₁
          · rw [show z = 1/2 from min_eq_right h']
            nlinarith [sq_nonneg (b-1/2)]
        have aux : 0 ≤ r^2 - z*(1-r) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-r by linarith)]
        linarith only [rz, mul_nonneg (mul_nonneg (show 0 ≤ r by linarith)
          (sub_nonneg.mpr h)) aux]
      · have aux : 0 ≤ (1-2*r^2) + (1+r*(1-r))*(z-(1-r)) :=
          add_nonneg (by linarith) (mul_nonneg (by linarith) (sub_nonneg.mpr h))
        linarith only [bz, mul_nonneg (sub_nonneg.mpr h) aux]
    apply le_of_mul_le_mul_right _ pos
    linarith only [ez, mul_le_mul_of_nonneg_left cert hv]
  · apply le_of_mul_le_mul_right _ pos
    have cert : 4*r*(1+r)*B ≤ (r+z)^2 := by
      linarith only [mul_le_mul_of_nonneg_left bz (show 0 ≤ 4*r*(1+r) by
        have : 0 < r := by linarith
        positivity), sq_nonneg ((1+2*r)*z-r)]
    linarith only [mul_le_mul_of_nonneg_left cert hv, mul_le_mul_of_nonneg_left ez
      (show 0 ≤ 4*r*(1+r) by positivity)]

theorem profile_le {f : ℝ → ℝ} (hf : ∀ p ∈ probs, f p ≤ 1) (p : ℝ) (hp : p ∈ probs) :
    f p ≤ peak f := by
  refine le_csSup ⟨1, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha

theorem commuteProfile {t T v r : ℝ} (hT : 0 < T) (ht : aT*T ≤ t) (h4 : 4 ≤ v)
    (h : 1/2 ≤ r → (2*r^2 ≤ 1 → 1 ≤ v*(r*(1-r))) ∧ 4*r*(1+r) ≤ v) :
    r * Real.exp (-v*(t/T)) ≤ peak (dT t T) := by
  let c := Real.sqrt 2 / 2
  have cs : c^2 = 1/2 := by unfold c; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have cp : 0 < c := by unfold c; positivity
  have ch : 1/2 ≤ c := by nlinarith
  have cl : c < 1 := by nlinarith
  have ca : aT = (1-c)/2 := by unfold aT c; ring
  have ha : 0 < aT := by rw [ca]; linarith
  have tp : 0 < t := (mul_pos ha hT).trans_le ht
  have env : ∀ p ∈ probs, dT t T p ≤ peak (dT t T) := by
    apply profile_le
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1-p := by linarith [hp.2]
    exact (mul_le_of_le_one_right hp1.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))).trans (by linarith)
  have fit (s w : ℝ) (hs : 1/2 ≤ s) (hl : s < 1) (hw : 1 ≤ w*(s*(1-s))) :
      s * Real.exp (-w*(t/T)) ≤ peak (dT t T) := by
    refine le_trans ?_ (env (1-s) ⟨by linarith, by linarith⟩)
    unfold dT
    rw [sub_sub_cancel]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    have : 0 < 1-s := by linarith
    have : 0 < s := by linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_right hw tp.le]
  rcases le_total r (1/2) with hr|hr
  · exact (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans
      (fit _ v le_rfl (by norm_num) (by linarith))
  rcases le_total r c with hrc|hrc
  · exact fit r v hr (by linarith) ((h hr).1 (by nlinarith))
  let w := 4*c*(1+c)
  have hw : 1 ≤ w*(c*(1-c)) := by
    unfold w
    linear_combination (4*c^2-2)*cs
  have vw : 4*(1+2*c)*(r-c) ≤ v-w := by
    unfold w
    linarith [(h hr).2, sq_nonneg (r-c)]
  have rc := sub_nonneg.mpr hrc
  have vw0 : 0 ≤ v-w := le_trans (by positivity) vw
  have cwa : c * aT * (4*(1+2*c)) = 1 := by
    rw [ca]
    linear_combination (2-4*c)*cs
  have bound : r ≤ c * Real.exp ((v-w)*(t/T)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) cp.le)
    have h₁ := mul_le_mul_of_nonneg_left vw (mul_pos cp ha).le
    rw [← mul_assoc, cwa] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hT).mpr ht) vw0) cp.le
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le) ?_
  rw [mul_assoc, ← Real.exp_add, show (v-w)*(t/T) + -v*(t/T) = -w*(t/T) by ring]
  exact fit c w ch cl hw
end Mixing
