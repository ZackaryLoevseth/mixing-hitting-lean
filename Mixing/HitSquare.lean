module

public import Mixing.HitMoment
public import Mixing.HitFinish

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem hit_square_term {p r q h l w c f u θ δ : ℝ} (pp : 0 < p) (hp : 0 < h)
    (lp : 0 < l)
    (hs : p * (((1+r)*(l*h)-θ)*u-δ)^2 ≤ 4*r^2*q^2*(l*h)) :
    p*w*((1+r)*(c*u*f) - ((w*f^2+c*(θ*u+δ)*f)/l)/h) ≤ r^2*q^2*c^2 := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg c),
    mul_nonneg pp.le (sq_nonneg (c*(((1+r)*(l*h)-θ)*u-δ)-2*w*f))]

theorem variation_h_inner (C : Chain) (t p r : ℝ) (pr : p = 1-r) (hr : 1/2 ≤ r)
    (hr' : r^2+r ≤ 1) (ht : t*r = p^2*C.h) :
    C.d t ≤ r * Real.exp (-t/(p*C.h)) := by
  have hp : 0 < C.h := by linarith [C.times.pos, C.times.hit]
  have rp : 0 < r := by linarith
  have pp : 0 < p := by nlinarith
  let q := Real.exp (-t/(p*C.h))
  have qp : 0 < q := Real.exp_pos _
  let η := r*(2*r-1)/p^2
  have he : p^2*η = r*(2*r-1) := by unfold η; field_simp
  have e0 : 0 ≤ η := div_nonneg (mul_nonneg rp.le (by linarith)) (sq_nonneg _)
  have e1 : η ≤ 1 := (div_le_iff₀ (by positivity : 0 < p^2)).mpr (by nlinarith)
  apply C.test_bound
  intro F hf x hx
  let m := C.evolve t F x
  change m ≤ r*q
  by_cases mp : 0 < m
  · let b := 1-C.R.E F
    have bb : b ≤ 1 := sub_le_self _ (C.R.E_nonneg (fun z => (hf z).1))
    have variance : ∑ j ∈ C.modes, C.coeff F j ^ 2 ≤ (1-b)*b := by
      unfold b
      rw [sub_sub_cancel]
      exact C.test_variance F hf
    have bp : 0 < b := by
      have pos : ∃ j ∈ C.modes, C.coeff F j ≠ 0 := by
        by_contra! hf'
        exact mp.ne' (sum_eq_zero fun j hj => by simp [hf' j hj])
      obtain ⟨j, hj, h⟩ := pos
      have sg : 0 < (1-b)*b := lt_of_lt_of_le
        (sum_pos' (fun i _ => sq_nonneg _) ⟨j, hj, sq_pos_of_ne_zero h⟩) variance
      nlinarith
    apply hit_finish pr hr hr' he e0 e1 qp bp bb
    let w := (1-η)*m + η*b*q
    have wp : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr e1) mp.le) (by positivity)
    let Z := fun j => (w*(C.f j x)^2 + C.coeff F j * ((1-η)*C.q t j + η*q) * C.f j x) / C.l j
    have weighted : ∑ j ∈ C.modes, Z j ≤ w*C.h :=
      C.weighted_hit x F t m b (1-η) (η*q) w (fun z => (hf z).2) hx rfl (by linarith)
        (by positivity) (by unfold w; ring)
    have total : (∑ j ∈ C.modes, Z j) / C.h ≤ w := (div_le_iff₀ hp).mpr weighted
    change p*w*((1+r)*m-w) ≤ _
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left total ((1+r)*m))
      (mul_nonneg pp.le wp)) ?_
    rw [show m = ∑ j ∈ C.modes, C.coeff F j * C.q t j * C.f j x from rfl,
      mul_sum, sum_div, ← sum_sub_distrib, mul_sum]
    rw [mul_assoc (r^2*q^2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left variance (show 0 ≤ r^2*q^2 by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    exact hit_square_term pp hp (C.modeFacts.pos j hj)
      (hit_mode pr hr hr' he e0 e1 hp ht ((div_le_iff₀ hp).mp (C.gap j hj).2.1))
  · exact (le_of_not_gt mp).trans (mul_pos rp qp).le
end Mixing
