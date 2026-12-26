module

public import Mixing.WeightedLaw

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.Chain
variable (C : Chain)

theorem rowPoly_deriv (x y : C.V) (k : ℕ) (t u : ℝ) (r : ℝ) (hr : 0 < r)
    (er : C.rate k = r) :
    HasDerivAt (fun z => -Real.exp (-z) * C.rowPoly k x y (t-z/r))
      (Real.exp (-u)/r * C.rowPoly (k+1) x y (t-u/r)) u := by
  unfold rowPoly
  simp_rw [mul_sum]
  refine HasDerivAt.fun_sum (A := fun j z =>
    -Real.exp (-z) * (C.weightProd k j * Real.exp (-C.l j*(t-z/r))*C.U x j*C.U y j)) ?_
  intro j _
  have a := ((hasDerivAt_id' u).neg.exp).neg
  have b := (((((hasDerivAt_id' u).div_const r).const_sub t).const_mul (-C.l j)).exp.const_mul
    (C.weightProd k j)).mul_const (C.U x j)
  convert a.mul (b.mul_const (C.U y j)) using 1
  unfold weightProd
  rw [prod_range_succ, er]
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem rowPoly_integral (x y : C.V) (k : ℕ) (hk : k < C.n-1) (t : ℝ)
    (r : ℝ) (hr : 0 < r) (er : C.rate k = r) :
    (∫ u in (0:ℝ)..(t*r), Real.exp (-u)/r * C.rowPoly (k+1) x y (t-u/r)) ≤
      C.rowPoly k x y t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => -Real.exp (-z) * C.rowPoly k x y (t-z/r))
    (fun u _ => C.rowPoly_deriv x y k t u r hr er)
    (by apply Continuous.intervalIntegrable; unfold rowPoly; fun_prop)]
  simp only [mul_div_cancel_right₀ _ hr.ne', sub_self, neg_zero, Real.exp_zero, zero_div, sub_zero]
  linarith [mul_nonneg (Real.exp_pos (-(t*r))).le (C.rowPoly_nonneg k (by omega) x y)]

theorem scaleProd_pos (k : ℕ) (hk : k ≤ C.n-1) : 0 < C.scaleProd k :=
  prod_pos fun i hi => C.rate_pos i ((mem_range.mp hi).trans_le hk)

theorem rowPoly_end (x y : C.V) (t : ℝ) :
    C.rowPoly (C.n-1) x y t = C.scaleProd (C.n-1) * (Real.sqrt (C.pi x) * Real.sqrt (C.pi y)) := by
  have kills (j : C.V) (hj : j ≠ C.base) : C.weightProd (C.n-1) j = 0 := by
    let i := C.idx.symm j
    have lt : i.val < C.n-1 := by
      by_contra! h
      have e : i = C.zeroIdx.rev := by
        apply Fin.ext
        simp only [Fin.val_rev,zeroIdx]
        have := i.isLt
        omega
      exact hj (by rw [base, ← e]; exact (C.idx.apply_symm_apply _).symm)
    apply prod_eq_zero (mem_range.mpr lt)
    rw [rate_idx, show C.idx i = j from C.idx.apply_symm_apply _, sub_self]
  have baseval : C.weightProd (C.n-1) C.base = C.scaleProd (C.n-1) := by
    simp [weightProd,C.modeFacts.zero,scaleProd]
  have eq := C.modeFacts.constant x y
  have px := Real.sqrt_pos.mpr (C.R.pi_pos x)
  have py := Real.sqrt_pos.mpr (C.R.pi_pos y)
  unfold f pi at eq
  field_simp at eq
  rw [rowPoly, sum_eq_single_of_mem C.base (mem_univ _)
    (fun j _ hj => by rw [kills j hj]; ring), baseval, C.modeFacts.zero]
  simp only [neg_zero,zero_mul,Real.exp_zero,mul_one,pi,mul_assoc]
  rw [eq]
end Mixing.Chain
