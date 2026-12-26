module

public import Mixing.Moments

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.AHT

theorem dtail (n : ℕ) (y : ℝ) :
    HasDerivAt (tailPart (n+1)) (-Real.exp (-y) * y^n / n.factorial) y := by
  induction n with
  | zero =>
    rw [show tailPart (0+1) = fun z => Real.exp (-z) by funext z; simp [tailPart,seriesPart]]
    simpa using ((hasDerivAt_id' y).neg.exp)
  | succ n ih =>
    have e : tailPart (n+1+1) = fun z => tailPart (n+1) z +
        Real.exp (-z)*z^(n+1)/(n+1).factorial := by
      funext z
      rw [tailPart,tailPart,seriesPart,seriesPart,sum_range_succ]
      ring
    rw [e]
    convert ih.add (((hasDerivAt_id' y).neg.exp.mul
      ((hasDerivAt_id' y).pow (n+1))).div_const ((n+1).factorial : ℝ)) using 1
    simp only [Pi.pow_apply,Pi.neg_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    <;> ring

def pref (n : ℕ) (q x : ℝ) := Real.exp (-q*x) * q^(n+1) / n.factorial
def whole (n : ℕ) (q x : ℝ) := 1-tailPart (n+1) (q*x)

theorem dwhole (n : ℕ) (q x : ℝ) :
    HasDerivAt (whole n q) (pref n q x * x^n) x := by
  convert ((dtail n (q*x)).comp x ((hasDerivAt_id' x).const_mul q)).const_sub 1 using 1
  · rfl
  simp only [pref,mul_pow,pow_succ,neg_mul]
  ring

theorem mixed_formula (n : ℕ) {a q x : ℝ} (ha : 0 < a) (hq : 0 < q) (hx : 0 ≤ x)
    (eq : q = (n+1:ℝ)/(1-a)) :
    mixed (n+1) a x = tailPart (n+1) (q*x) +
      pref n q x * moment n 0 x (1/a-q) := by
  have hd : Differentiable ℝ (whole n q) := fun z => (dwhole n q z).differentiableAt
  have he : deriv (whole n q) = fun z => pref n q z * z^n :=
    funext fun z => (dwhole n q z).deriv
  have hc : Continuous (deriv (whole n q)) := by rw [he]; unfold pref; fun_prop
  have hz : whole n q 0 = 0 := by simp [whole,tailPart,seriesPart,sum_range_succ']
  have e := ode ha hd.continuous x
  rw [derivative_sm ha hd hc hz, he] at e
  have h₁ : ∀ t, 0 ≤ t → block ((1-a)/((n+1:ℕ):ℝ)) (n+1) t = whole n q t := by
    intro t ht
    have eb : (1-a)/((n+1:ℕ):ℝ) = 1/q := by rw [eq,Nat.cast_add,Nat.cast_one,one_div,inv_div]
    rw [eb,block_formula (one_div_pos.mpr hq) _ ht,whole,one_div,div_inv_eq_mul,mul_comm t]
  have h₂ : a * sm a (fun z => pref n q z * z^n) x =
      pref n q x * moment n 0 x (1/a-q) := by
    unfold sm moment
    rw [← mul_assoc,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
      (fun z => pref n q x * ink n 0 x (1/a-q) z) x
    rw [sub_self,sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only [pref,ink]
    rw [pow_zero,one_mul,sub_sub_cancel]
    have ee : Real.exp (-x/a) * Real.exp (z/a) * Real.exp (-q*z) =
        Real.exp (-q*x) * Real.exp (-(1/a-q)*(x-z)) := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [show a * (Real.exp (-x/a)/a) = Real.exp (-x/a) by field_simp]
    linear_combination (q^(n+1)*z^n/(n.factorial:ℝ)) * ee
  rw [h₂,whole] at e
  rw [mixed,sm_congr h₁ a x hx]
  linarith only [e]

end Mixing.AHT

