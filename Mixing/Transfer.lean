module

public import Mixing.Smoothing

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.AHT

variable {a b c d : ℝ} {f : ℝ → ℝ}

theorem resolve (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hf : Continuous f) :
    sm a (sm b f) = fun x => (a * sm a f x - b * sm b f x)/(a-b) := by
  apply sm_unique ha (csm hb hf) (by simp)
  intro x
  convert (((dsm ha hf x).const_mul a).sub ((dsm hb hf x).const_mul b)).div_const (a-b) using 1
  unfold flux
  field_simp [sub_ne_zero.mpr hab]
  ring

theorem commute (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) :
    sm a (sm b f) = sm b (sm a f) := by
  by_cases e : a = b
  · rw [e]
  rw [resolve ha hb e hf,resolve hb ha (Ne.symm e) hf]
  funext x
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem four (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hf : Continuous f) :
    sm a (sm b (sm c (sm d f))) = sm c (sm d (sm a (sm b f))) := by
  rw [commute hb hc (csm hd hf), commute ha hc (csm hb (csm hd hf)),
    commute hb hd hf,commute ha hd (csm hb hf)]

def slope (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (flux b f x - flux a (sm b f) x)/a

theorem slope_eq (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (x : ℝ) :
    slope a b f x = deriv (deriv (sm a (sm b f))) x := by
  have h : deriv (sm a (sm b f)) = flux a (sm b f) :=
    funext fun y => (dsm ha (csm hb hf) y).deriv
  rw [h]
  exact (((dsm hb hf x).sub (dsm ha (csm hb hf) x)).div_const a).deriv.symm

theorem recover (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (x : ℝ) :
    f x = sm a (sm b f) x + (a+b) * deriv (sm a (sm b f)) x +
      a*b * deriv (deriv (sm a (sm b f))) x := by
  rw [← slope_eq ha hb hf,(dsm ha (csm hb hf) x).deriv]
  unfold slope flux
  field_simp
  ring

/-- Exact finite change in the CDF after moving mass from b to a. -/
theorem transfer (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : Continuous f) (he : a+b = c+d) (x : ℝ) :
    sm c (sm d f) x - sm a (sm b f) x =
      (a*b-c*d) * slope c d (sm a (sm b f)) x := by
  have u := recover ha hb (csm hc (csm hd hf)) x
  have v := recover hc hd (csm ha (csm hb hf)) x
  rw [four ha hb hc hd hf,he] at u
  rw [slope_eq hc hd (csm ha (csm hb hf))]
  linarith only [u,v]

end Mixing.AHT

