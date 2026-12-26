module

public import Mixing.OptimalPair

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.AHT
variable {a b x y : ℝ} {f : ℝ → ℝ}

/-- Only the one-sided implication needed from the density mode lemma. -/
structure Shape (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  start : 0 ≤ f 0
  drop : ∀ {x y : ℝ}, 0 < x → x < y → deriv f x ≤ 0 → deriv f y < 0

def damp (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := Real.exp (x/b) * (f x - sm b f x)

theorem ddamp (hb : 0 < b) (hf : Shape f) (x : ℝ) :
    HasDerivAt (damp b f) (Real.exp (x/b)*deriv f x) x := by
  convert (((hasDerivAt_id' x).div_const b).exp.mul
    ((hf.diff x).hasDerivAt.sub (dsm hb hf.diff.continuous x))) using 1
  · rfl
  simp only [flux,Pi.sub_apply]
  ring

theorem damp_le (hb : 0 < b) (hf : Shape f) (x : ℝ) :
    deriv (sm b f) x ≤ 0 ↔ damp b f x ≤ 0 := by
  rw [(dsm hb hf.diff.continuous x).deriv,flux,damp,div_le_iff₀ hb,zero_mul,
    ← mul_zero (Real.exp (x/b)),mul_le_mul_iff_right₀ (Real.exp_pos _)]
  simp

theorem earlier (hb : 0 < b) (hf : Shape f) (hx : 0 < x)
    (hv : deriv (sm b f) x ≤ 0) : deriv f x < 0 := by
  have cont : Continuous (damp b f) :=
    continuous_iff_continuousAt.mpr fun t => (ddamp hb hf t).continuousAt
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope (damp b f)
    (fun t => Real.exp (t/b)*deriv f t) hx cont.continuousOn (fun t _ => ddamp hb hf t)
  apply hf.drop hc.1 hc.2
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (c/b))).mp
  rw [mul_zero]
  rw [e]
  have h₀ : 0 ≤ damp b f 0 := by simpa [damp] using hf.start
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (((damp_le hb hf x).mp hv).trans h₀)) (sub_nonneg.mpr hx.le)

theorem later (hb : 0 < b) (hf : Shape f) (hx : 0 < x)
    (h : 0 ≤ deriv f x) : 0 < deriv (sm b f) x :=
  lt_of_not_ge fun hv => (earlier hb hf hx hv).not_ge h

theorem Shape.smoothed (hf : Shape f) (hb : 0 < b) : Shape (sm b f) := by
  refine ⟨fun x => (dsm hb hf.diff.continuous x).differentiableAt,by simp,?_⟩
  intro x y hx hxy hv
  have cont : Continuous (damp b f) :=
    continuous_iff_continuousAt.mpr fun t => (ddamp hb hf t).continuousAt
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope (damp b f)
    (fun t => Real.exp (t/b)*deriv f t) hxy cont.continuousOn (fun t _ => ddamp hb hf t)
  have hd := hf.drop hx hc.1 (earlier hb hf hx hv).le
  have neg := mul_neg_of_pos_of_neg (Real.exp_pos (c/b)) hd
  rw [e,div_lt_iff₀ (sub_pos.mpr hxy),zero_mul,sub_neg] at neg
  have h := neg.trans_le ((damp_le hb hf x).mp hv)
  rw [damp,← mul_zero (Real.exp (y/b)),mul_lt_mul_iff_right₀ (Real.exp_pos _)] at h
  rw [(dsm hb hf.diff.continuous y).deriv,flux]
  exact div_neg_of_neg_of_pos h hb

theorem derivative_sm (hb : 0 < b) (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f)) (hz : f 0 = 0) :
    deriv (sm b f) = sm b (deriv f) := by
  have he : deriv (sm b f) = flux b f := funext fun t => (dsm hb hf.continuous t).deriv
  rw [he]
  symm
  apply sm_unique hb hd (by simp [flux,hz])
  exact fun t => (((hf t).hasDerivAt.sub (dsm hb hf.continuous t)).div_const b)

theorem shape_one (hb : 0 < b) : Shape (deriv (sm b (fun _ => 1))) := by
  have he : sm b (fun _ => 1) = fun x => 1 - Real.exp (-x/b) := by
    apply sm_unique hb continuous_const (by simp)
    intro x
    convert ((((hasDerivAt_id' x).neg.div_const b).exp).const_sub 1) using 1
    simp only [Pi.neg_apply]
    ring
  have eq : deriv (sm b (fun _ => 1)) = fun x => Real.exp (-x/b)/b := by
    funext x
    rw [(dsm hb continuous_const x).deriv,flux,he]
    simp
  rw [eq]
  have h (t : ℝ) : HasDerivAt (fun x => Real.exp (-x/b)/b)
      (Real.exp (-t/b)*(-1/b)/b) t :=
    (((hasDerivAt_id' t).neg.div_const b).exp).div_const b
  refine ⟨fun t => (h t).differentiableAt,by positivity,?_⟩
  intro x y _ _ _
  rw [(h y).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
    (div_neg_of_neg_of_pos (by norm_num) hb)) hb
end Mixing.AHT

