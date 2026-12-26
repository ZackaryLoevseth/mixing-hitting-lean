module

public import Mixing.PathModes

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Mixing.PathData

theorem positive_right {f : ℝ → ℝ} {v : ℝ} (d : HasDerivAt f v 0) (h : 0 < v) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), f 0 < f δ := by
  filter_upwards [self_mem_nhdsWithin,d.tendsto_slope_zero_right.eventually (lt_mem_nhds h)] with δ hδ hd
  simp only [zero_add,smul_eq_mul] at hd
  exact sub_pos.mp (pos_of_mul_pos_right hd (inv_nonneg.mpr (show 0 < δ from hδ).le))

theorem split_roots {T P : ℝ → ℝ} {w u v : ℝ} (hw : 0 < w) (hT : T 0 = w)
    (hP : P 0 = 0) (dT : HasDerivAt T (u+v) 0) (dP : HasDerivAt P (w*v) 0) :
    ∃ L F : ℝ → ℝ, L 0 = w ∧ F 0 = 0 ∧ HasDerivAt L u 0 ∧ HasDerivAt F v 0 ∧
    ∀ᶠ δ in 𝓝[>] (0:ℝ), F δ < L δ ∧ L δ + F δ = T δ ∧ L δ*F δ = P δ := by
  let D := fun δ => T δ ^ 2 - 4*P δ
  have dD := (dT.pow 2).fun_sub (dP.const_mul 4)
  have e : D 0 = w^2 := by simp [D,hT,hP]
  have pos : 0 < D 0 := by rw [e]; positivity
  let L := fun δ => (T δ + Real.sqrt (D δ))/2
  have l : L 0 = w := by unfold L; rw [e,hT,Real.sqrt_sq hw.le]; ring
  have dl : HasDerivAt L u 0 := by
    convert! (dT.fun_add (dD.sqrt pos.ne')).div_const 2 using 1
    simp [hT,hP,Real.sqrt_sq hw.le]
    <;> field_simp <;> ring
  refine ⟨L,fun δ => T δ - L δ,l,by simp [l,hT],dl,?_,?_⟩
  · convert! dT.fun_sub dl using 1
    ring
  have ev : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < D δ := dD.continuousAt.eventually (lt_mem_nhds pos)
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with δ hδ
  have sq := Real.sq_sqrt hδ.le
  have rt := Real.sqrt_pos.mpr hδ
  unfold L
  refine ⟨by linarith,by ring,?_⟩
  change Real.sqrt (D δ)^2 = T δ^2-4*P δ at sq
  linear_combination -sq/4

def below (t L F z : ℝ) := ((L-z)*decayAt t L-F^2/t)/(L-F)

theorem gain {L F t z : ℝ → ℝ} {w u v y b : ℝ}
    (hw : 0 < w) (ht : 0 < t 0) (l : L 0 = w) (f : F 0 = 0) (a : z 0 = 0)
    (dl : HasDerivAt L u 0) (df : HasDerivAt F v 0)
    (dt : HasDerivAt t y 0) (dz : HasDerivAt z b 0)
    (good : 0 < v-b-y + t 0*u/w) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), decayAt (t 0) w < below (t δ) (L δ) (F δ) (z δ) := by
  have h : HasDerivAt (fun δ => below (t δ) (L δ) (F δ) (z δ))
      (decayAt (t 0) w * (v-b-y+t 0*u/w)/w) 0 := by
    have de := (dt.neg.fun_div dl (by rw [l]; exact hw.ne')).exp
    convert! ((((dl.fun_sub dz).fun_mul de).fun_sub ((df.pow 2).fun_div dt ht.ne')).fun_div
      (dl.fun_sub df) (by simp [l,f,hw.ne'])) using 1
    simp [decayAt,l,f,a]
    <;> field_simp <;> ring
  have ev := positive_right h (div_pos (mul_pos (Real.exp_pos _) good) hw)
  simpa [below,l,f,a,hw.ne'] using ev

theorem lowBound {t L F z : ℝ} (ht : 0 < t) (hf : 0 < F) (diff : F < L) (hz : 0 ≤ z) :
    below t L F z ≤ intercept t L F - z*(decayAt t L - decayAt t F)/(L-F) := by
  have small : decayAt t F ≤ F/t := by
    unfold decayAt
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have u : t/F ≤ Real.exp (t/F) := by linarith [Real.add_one_le_exp (t/F)]
    nlinarith [mul_le_mul_of_nonneg_right u (show 0 ≤ F/t by positivity),
      show (t/F)*(F/t) = 1 by field_simp]
  unfold below intercept
  rw [← sub_div,div_le_div_iff_of_pos_right (sub_pos.mpr diff)]
  have h : F*decayAt t F ≤ F^2/t := (mul_le_mul_of_nonneg_left small hf.le).trans_eq (by ring)
  linarith only [h,mul_nonneg hz (show 0 ≤ decayAt t F from (Real.exp_pos _).le)]

end Mixing.PathData
