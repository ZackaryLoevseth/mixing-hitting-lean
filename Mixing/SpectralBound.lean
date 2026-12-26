module

public import Mixing.PolyIntegral

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing
namespace Chain
variable (C : Chain)

def ascRate (i : ℕ) := if i < C.n-1 then C.rate (C.n-2-i) else 1

theorem asc_pos (i : ℕ) : 0 < C.ascRate i := by
  unfold ascRate
  split
  · exact C.rate_pos _ (by omega)
  · exact one_pos

theorem asc_lam (i : Fin C.n) (hi : i.val ≠ 0) : C.ascRate (i.val-1) = C.lam i := by
  have h : i.val-1 < C.n-1 := by omega
  rw [ascRate, ite_eq_left h, show C.n-2-(i.val-1) = i.rev.val by rw [Fin.val_rev]; omega,
    rate, dite_eq_left i.rev.isLt]
  rfl

theorem tail_eq (t : ℝ) :
    spectralTail C t = 1-weightedCDF C.ascRate (C.n-1) t := by
  let : IsProbabilityMeasure exponentials := exp_prob
  let f := fun j : ℕ => fun ω : ℕ → ℝ => ω j / C.ascRate (j-1)
  have eq (ω : ℕ → ℝ) : (∑ i : Fin C.n, if i.val = 0 then (0:ℝ) else ω i.val / C.lam i)
      = weightedSum C.ascRate (C.n-1) ω := by
    calc
      _ = ∑ i : Fin C.n, if i.val = 0 then 0 else f i.val ω := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i.val = 0
        · simp [hi]
        · simp [f,hi,C.asc_lam i hi]
      _ = _ := by
        rw [Bridge.skip_zero C.n (le_trans (by decide : 1 ≤ 2) C.size) (fun j => f j ω)]
        unfold weightedSum f
        rw [← Fin.sum_univ_eq_sum_range]
        simp
  unfold spectralTail weightedCDF
  simp_rw [eq]
  rw [show {ω | t < weightedSum C.ascRate (C.n-1) ω} =
      {ω | weightedSum C.ascRate (C.n-1) ω ≤ t}ᶜ by ext; simp,
    measureReal_compl (measurableSet_le (by unfold weightedSum; fun_prop) measurable_const),
    probReal_univ]

theorem rowPoly_start (x y : C.V) (t : ℝ) :
    C.rowPoly 0 x y t = C.P t x y / C.pi y * (Real.sqrt (C.pi x)*Real.sqrt (C.pi y)) := by
  have eq : C.P t x y / C.pi y = ∑ j, C.q t j * C.f j x * C.f j y := by
    rw [C.kernel, ← add_sum_erase _ _ (mem_univ C.base),
      show C.q t C.base = 1 by simp [q,C.modeFacts.zero], one_mul, C.modeFacts.constant]
    rfl
  rw [eq, sum_mul]
  have px := Real.sqrt_pos.mpr (C.R.pi_pos x)
  have py := Real.sqrt_pos.mpr (C.R.pi_pos y)
  refine sum_congr rfl fun j _ => ?_
  simp only [weightProd,range_zero,prod_empty,one_mul,q,f,pi]
  field_simp

theorem rowPoly_bound (x y : C.V) (m k : ℕ) (hk : k+m = C.n-1) (t : ℝ) (ht : 0 ≤ t) :
    C.scaleProd k * (Real.sqrt (C.pi x)*Real.sqrt (C.pi y)) * weightedCDF C.ascRate m t ≤
      C.rowPoly k x y t := by
  let : IsProbabilityMeasure exponentials := exp_prob
  let s := Real.sqrt (C.pi x)*Real.sqrt (C.pi y)
  induction m generalizing k t with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [hk, rowPoly_end]
    simp [weightedCDF,weightedSum,ht]
  | succ m ih =>
    let r := C.ascRate m
    have rp : 0 < r := C.asc_pos _
    have hk' : k < C.n-1 := by omega
    have er : C.rate k = r := by
      unfold r ascRate
      rw [ite_eq_left (show m < C.n-1 by omega), show C.n-2-m = k by omega]
    rw [weightedCDF_integral _ C.asc_pos _ ht, ← intervalIntegral.integral_const_mul]
    apply le_trans _ (C.rowPoly_integral x y k hk' t r rp er)
    apply intervalIntegral.integral_mono_on (mul_nonneg ht rp.le)
      ((weightedCDF_integrable C.ascRate m t r rp).const_mul _)
      (by apply Continuous.intervalIntegrable; unfold rowPoly; fun_prop)
    intro z hz
    have pos := sub_nonneg.mpr ((div_le_iff₀ rp).mpr hz.2)
    have q := mul_le_mul_of_nonneg_left (ih (k+1) (by omega) (t-z/r) pos)
      (show 0 ≤ Real.exp (-z)/r by positivity)
    refine le_trans (le_of_eq ?_) q
    rw [show C.scaleProd (k+1) = C.scaleProd k * r by unfold scaleProd; rw [prod_range_succ, er]]
    change C.scaleProd k * s * (Real.exp (-z) * weightedCDF C.ascRate m (t-z/r)) =
      Real.exp (-z)/r * (C.scaleProd k * r * s * weightedCDF C.ascRate m (t-z/r))
    field_simp
end Chain

theorem sep_spectral (C : Chain) (t : ℝ) (ht : 0 ≤ t) : C.sep t ≤ spectralTail C t := by
  rw [C.tail_eq]
  refine ciSup_le fun x => ciSup_le fun y => ?_
  have h := C.rowPoly_bound x y (C.n-1) 0 (by omega) t ht
  rw [C.rowPoly_start, show C.scaleProd 0 = 1 by simp [Chain.scaleProd], one_mul, mul_comm] at h
  have px : 0 < C.pi x := C.R.pi_pos _
  have py : 0 < C.pi y := C.R.pi_pos _
  exact sub_le_sub_left (le_of_mul_le_mul_right h (by positivity)) _
end Mixing
