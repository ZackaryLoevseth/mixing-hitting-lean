module

public import Mixing.VariationT

@[expose] public section

noncomputable section
namespace Mixing

/-- A tangent bound for the exponential suffices. The polynomial remainder
after clearing denominators is (v−1)² (2pv + 2−3r). -/
theorem hit_tangent {p r η v : ℝ} (pr : p = 1-r) (hr : 1/2 ≤ r)
    (hr' : r^2+r ≤ 1) (he : p^2*η = r*(2*r-1)) (e0 : 0 ≤ η) (e1 : η ≤ 1)
    (vp : 0 < v) (v2 : 2*p ≤ v^2) :
    (((1+r)*v^2-p+p*η)*Real.exp (-((v^2-1)*p/r)) - p*η)^2 ≤ (2*r*v)^2 := by
  have rp : 0 < r := by linarith
  have pp : 0 < p := by nlinarith
  have s : 0 ≤ 2-3*r := by nlinarith [sq_nonneg (r-2/3)]
  have pv : p ≤ v := by nlinarith
  let u := (v^2-1)*p/r
  let N := 2*r*v+p*η
  let D := (1+r)*v^2-p+p*η
  have cert : N*(u+1)-D = (v-1)^2 * (2*p*v+2-3*r) := by
    unfold N u D
    field_simp
    subst p
    linear_combination (v^2-1)*he
  have upper : D ≤ N*Real.exp u := by
    have nn : 0 ≤ N := by unfold N; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) nn)
    linarith only [cert, mul_nonneg (sq_nonneg (v-1)) (by nlinarith : 0 ≤ 2*p*v+2-3*r)]
  have lower : 0 ≤ D := by
    unfold D
    linarith [mul_nonneg rp.le (sq_nonneg v), mul_nonneg pp.le e0]
  change (D*Real.exp (-u) - p*η)^2 ≤ _
  apply sq_le_sq.mpr
  rw [abs_of_pos (by positivity : 0 < 2*r*v)]
  apply abs_le.mpr
  rw [Real.exp_neg, ← div_eq_mul_inv]
  constructor
  · nlinarith [div_nonneg lower (Real.exp_pos u).le]
  · have bound := (div_le_iff₀ (Real.exp_pos u)).mpr upper
    unfold N at bound
    linarith

theorem hit_mode {p r η l h t : ℝ} (pr : p = 1-r) (hr : 1/2 ≤ r)
    (hr' : r^2+r ≤ 1) (he : p^2*η = r*(2*r-1)) (e0 : 0 ≤ η) (e1 : η ≤ 1)
    (hh : 0 < h) (ht : t*r = p^2*h) (hl : 2 ≤ l*h) :
    p * (((1+r)*(l*h)-(1-η))*Real.exp (-l*t) - η*Real.exp (-t/(p*h)))^2 ≤
      4*r^2*Real.exp (-t/(p*h))^2*(l*h) := by
  have rp : 0 < r := by linarith
  have pp : 0 < p := by nlinarith
  let v := Real.sqrt (p*(l*h))
  have lh : 0 < l*h := by linarith
  have vp : 0 < v := Real.sqrt_pos.mpr (mul_pos pp lh)
  have vs : v^2 = p*(l*h) := Real.sq_sqrt (mul_pos pp lh).le
  have bound := hit_tangent pr hr hr' he e0 e1 vp (by nlinarith)
  have ex : -((v^2-1)*p/r) + -t/(p*h) = -l*t := by
    rw [vs]
    field_simp
    linear_combination (p*l*h-1)*ht
  apply le_of_mul_le_mul_left _ pp
  have a := mul_le_mul_of_nonneg_right bound (sq_nonneg (Real.exp (-t/(p*h))))
  rw [← mul_pow, sub_mul, mul_assoc, ← Real.exp_add, ex, mul_pow (2*r) v, vs] at a
  linarith only [a]
end Mixing
