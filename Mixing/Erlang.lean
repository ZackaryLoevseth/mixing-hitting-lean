module

public import Mixing.SumLaw

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing

def seriesPart (k : ℕ) (x : ℝ) := ∑ j ∈ range k, x^j / (j.factorial : ℝ)
def tailPart (k : ℕ) (x : ℝ) := Real.exp (-x) * seriesPart k x

theorem series_integral (k : ℕ) (t : ℝ) :
    ∫ x in (0:ℝ)..t, seriesPart k (t-x) = seriesPart (k+1) t - 1 := by
  rw [intervalIntegral.integral_comp_sub_left (seriesPart k), sub_self, sub_zero]
  unfold seriesPart
  rw [intervalIntegral.integral_finsetSum (f := fun i x => x^i / (i.factorial : ℝ))
    (fun i _ => (by fun_prop : Continuous fun x : ℝ => x^i / (i.factorial : ℝ)).intervalIntegrable _ _)]
  rw [sum_range_succ' (fun i => t^i / (i.factorial : ℝ))]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right]
  refine sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem sumCDF_formula (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    sumCDF k t = 1-tailPart k t := by
  let : IsProbabilityMeasure exponentials := exp_prob
  induction k generalizing t with
  | zero => simp [sumCDF, GammaSum, ht, tailPart, seriesPart]
  | succ k ih =>
    rw [sumCDF_integral k ht]
    have expInt : ∫ x in (0:ℝ)..t, Real.exp (-x) = 1-Real.exp (-t) := by
      simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := t) Real.exp 0).trans
        (integral_exp (a := 0-t) (b := 0-0))
    calc
      _ = ∫ x in (0:ℝ)..t, Real.exp (-x) - Real.exp (-t)*seriesPart k (t-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le ht] at hx
        dsimp only
        rw [ih _ (sub_nonneg.mpr hx.2), tailPart, mul_sub, mul_one, ← mul_assoc,
          ← Real.exp_add, show -x + -(t-x) = -t by ring]
      _ = _ := by
        rw [intervalIntegral.integral_sub
          (by exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).intervalIntegrable _ _)
          (by apply Continuous.intervalIntegrable; unfold seriesPart; fun_prop),
          intervalIntegral.integral_const_mul, series_integral, expInt, tailPart]
        ring

theorem sum_tail (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    exponentials.real {ω | t < GammaSum k ω} = tailPart k t := by
  let : IsProbabilityMeasure exponentials := exp_prob
  rw [show {ω | t < GammaSum k ω} = {ω | GammaSum k ω ≤ t}ᶜ by ext; simp,
    measureReal_compl (measurableSet_le (by unfold GammaSum; fun_prop) measurable_const),
    probReal_univ]
  change 1-sumCDF k t = _
  rw [sumCDF_formula k t ht, sub_sub_cancel]

theorem erlang_formula : ErlangFormula := by
  intro k _ x hx
  exact sum_tail k (k*x) (by positivity)
end Mixing
