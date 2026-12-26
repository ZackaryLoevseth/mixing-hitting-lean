module

public import Mixing.Normalize

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.AHT

def sm (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-t/b) / b * ∫ y in (0:ℝ)..t, Real.exp (y/b)*f y

def flux (b : ℝ) (f : ℝ → ℝ) (t : ℝ) := (f t - sm b f t)/b

variable {b : ℝ} {f : ℝ → ℝ}

@[simp] theorem sm_zero (b : ℝ) (f : ℝ → ℝ) : sm b f 0 = 0 := by simp [sm]

theorem dsm (hb : 0 < b) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (sm b f) (flux b f t) t := by
  have h : Continuous (fun y => Real.exp (y/b)*f y) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have he := ((((hasDerivAt_id' t).neg.div_const b).exp).div_const b).mul hi
  convert he using 1
  · rfl
  simp only [flux, sm, Pi.neg_apply]
  rw [neg_div,Real.exp_neg]
  field_simp
  ring

theorem csm (hb : 0 < b) (hf : Continuous f) : Continuous (sm b f) :=
  continuous_iff_continuousAt.mpr fun t => (dsm hb hf t).continuousAt

theorem cflux (hb : 0 < b) (hf : Continuous f) : Continuous (flux b f) :=
  (hf.sub (csm hb hf)).div_const _

theorem sm_unique (hb : 0 < b) (hf : Continuous f) {g : ℝ → ℝ}
    (hz : g 0 = 0) (hd : ∀ x, HasDerivAt g ((f x-g x)/b) x) : sm b f = g := by
  let h := fun x => Real.exp (x/b) * (sm b f x - g x)
  have dh (x : ℝ) : HasDerivAt h 0 x := by
    convert (((hasDerivAt_id' x).div_const b).exp.mul ((dsm hb hf x).sub (hd x))) using 1
    simp only [flux,Pi.sub_apply]
    ring
  funext x
  have e := is_const_of_deriv_eq_zero (fun y => (dh y).differentiableAt)
    (fun y => (dh y).deriv) x 0
  simpa [h,hz,Real.exp_ne_zero, sub_eq_zero] using e

theorem sm_conv (hb : 0 < b) (f : ℝ → ℝ) (x : ℝ) :
    sm b f x = ∫ z in (0:ℝ)..(x/b), Real.exp (-z) * f (x-b*z) := by
  have e := intervalIntegral.integral_comp_mul_add (a := 0) (b := x/b)
    (fun y => Real.exp (y/b)*f y) (neg_ne_zero.mpr hb.ne') x
  rw [mul_zero,zero_add,show -b*(x/b)+x=0 by field_simp; ring,
    intervalIntegral.integral_symm (a := 0) (b := x), smul_eq_mul,inv_neg,neg_mul_neg] at e
  unfold sm
  rw [div_eq_mul_inv, mul_assoc, ← e, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [← mul_assoc, ← Real.exp_add,show -x/b+(-b*z+x)/b = -z by field_simp; ring,
      show -b*z+x=x-b*z by ring]

theorem extend {s : Finset ℕ} {a : ℕ → ℝ} {i : ℕ} (hi : i ∉ s)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hp : 0 < a i)
    (hf : ∀ t, 0 ≤ t → F s a t = f t) (t : ℝ) (ht : 0 ≤ t) :
    F (insert i s) a t = sm (a i) f t := by
  rw [F_conv a hi ha hp ht, sm_conv hp]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (div_nonneg ht hp.le)] at hz
  dsimp only
  rw [hf _ (sub_nonneg.mpr ((le_div_iff₀' hp).mp hz.2))]

theorem extend_zero {s : Finset ℕ} {a : ℕ → ℝ} {i : ℕ} (hi : i ∉ s)
    (hp : a i = 0) : F (insert i s) a = F s a := by
  funext x
  simp [F,total,sum_insert hi,hp]

theorem represents {s : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t, 0 ≤ t → F s a t = f t := by
  induction s using Finset.induction_on with
  | empty =>
    let : IsProbabilityMeasure exponentials := exp_prob
    exact ⟨fun _ => 1,continuous_const,fun t ht => by simp [F,total,ht]⟩
  | @insert i s hi ih =>
    have h := fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨f,hc,hf⟩ := ih h
    rcases (ha i (mem_insert_self _ _)).eq_or_lt with hz|hp
    · exact ⟨f,hc,by rw [extend_zero hi hz.symm]; exact hf⟩
    · exact ⟨sm (a i) f,csm hp hc,extend hi h hp hf⟩

end Mixing.AHT

