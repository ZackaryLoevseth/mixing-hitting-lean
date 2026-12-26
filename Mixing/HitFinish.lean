module

public import Mixing.HitScalar

@[expose] public section

noncomputable section
namespace Mixing

theorem hit_finish {p r η m q b : ℝ} (pr : p = 1-r) (hr : 1/2 ≤ r)
    (hr' : r^2+r ≤ 1) (he : p^2*η = r*(2*r-1)) (e0 : 0 ≤ η) (e1 : η ≤ 1)
    (qp : 0 < q) (bp : 0 < b) (bb : b ≤ 1)
    (h : let w := (1-η)*m + η*b*q
         p*w*((1+r)*m-w) ≤ r^2*q^2*(1-b)*b) : m ≤ r*q := by
  by_contra! bad
  have rp : 0 < r := by linarith
  have pp : 0 < p := by nlinarith
  have mp : 0 < m := (mul_pos rp qp).trans bad
  have θ : 0 ≤ 1-η := by linarith
  let w := (1-η)*m + η*b*q
  have wp : 0 < w := by
    unfold w
    rcases e0.eq_or_lt with e|e
    · rw [← e]; simpa
    · positivity
  have re : 0 ≤ r^2-p*η^2 := by
    have t : p*η ≤ r^2 := by
      apply le_of_mul_le_mul_left _ pp
      linarith only [he, mul_nonneg rp.le (sub_nonneg.mpr hr'),
        congrArg (· * r^2) pr]
    nlinarith [mul_nonneg pp.le (show 0 ≤ η-η^2 by nlinarith)]
  have good : 0 < (r+η)*w + (1-η)*q*((r+η)*r-η*b) := by
    by_cases low : η ≤ 1/4
    · have : 0 ≤ (r+η)*r-η*b := by nlinarith
      positivity
    · have d : 0 < r+η-(1-η) := by linarith
      have big := mul_pos (mul_pos (mul_pos d (show 0 < η by linarith)) bp) qp
      unfold w
      linarith only [big, mul_nonneg (mul_pos (add_pos_of_pos_of_nonneg rp e0) mp).le θ,
        mul_nonneg (mul_nonneg θ qp.le) (mul_pos (add_pos_of_pos_of_nonneg rp e0) rp).le]
  have id : p*w*((1+r)*m-w) - r^2*q^2*(1-b)*b =
      p*(m-r*q)*((r+η)*w + (1-η)*q*((r+η)*r-η*b)) +
      (r^2-p*η^2)*q^2*(b-r)^2 := by
    unfold w
    subst p
    linear_combination (r-b)*q^2*r*he
  have pos := mul_pos (mul_pos pp (sub_pos.mpr bad)) good
  have nn := mul_nonneg (mul_nonneg re (sq_nonneg q)) (sq_nonneg (b-r))
  change p*w*((1+r)*m-w) ≤ _ at h
  linarith only [pos, nn, id, h]
end Mixing
