module

public import Mixing.PathWitness

@[expose] public section

noncomputable section
namespace Mixing.PathData

theorem peak_upper {p : ℝ} (hp : p ∈ probs) (f : ℝ → ℝ)
    (h : ∀ y ∈ probs, (p-y)/(1-p) ≤ f y-f p) :
    peak (fun y => (1-y)*Real.exp (-f y)) ≤ (1-p)*Real.exp (-f p) := by
  have b : 0 < 1-p := by linarith [hp.2]
  refine csSup_le ⟨_,p,hp,rfl⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  have d : (1-y)/(1-p) ≤ Real.exp (f y-f p) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [show (1-y)/(1-p) = (p-y)/(1-p)+1 by field_simp; ring]
    exact add_le_add_left (h y hy) _
  have e := mul_le_mul_of_nonneg_right ((div_le_iff₀ b).mp d) (Real.exp_pos (-f y)).le
  refine e.trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,show f y-f p + -f y = -f p by ring,mul_comm]

theorem rootH {x : ℝ} (hx : 0 < x) (h : x < 1/2) :
    ∃ p ∈ probs, p < 1/2 ∧ x*(1-p) = p^2 ∧ (x < ah → 0 < 1-3*p+p^2) := by
  let f := fun p : ℝ => p^2-x*(1-p)
  obtain ⟨p,⟨lo,hi⟩,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f 0) (f (1/2)) by unfold f; constructor <;> linarith)
  unfold f at e
  have hp := lo.lt_of_ne (by intro u; rw [← u] at e; linarith)
  have hu := hi.lt_of_ne (by intro u; rw [u] at e; linarith)
  refine ⟨p,⟨hp,hi⟩,hu,by linarith,?_⟩
  intro h'
  have sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  let k := (3-Real.sqrt 5)/2
  have kk : k^2 = ah*(1-k) := by unfold k ah; linarith
  have k0 : 0 < k := by unfold k; nlinarith
  have kp : p < k := by
    by_contra! bad
    have v := mul_lt_mul_of_pos_right h' (show 0 < 1-p by linarith)
    nlinarith [mul_le_mul_of_nonneg_left bad (hx.trans h').le]
  unfold k at kp
  nlinarith [mul_pos (show 0 < (3-Real.sqrt 5)/2-p by linarith)
    (show 0 < (3+Real.sqrt 5)/2-p by linarith [Real.sqrt_nonneg 5])]

theorem rootT {x : ℝ} (hx : 0 < x) (h : x < aT) :
    ∃ p ∈ probs, x*(1-2*p) = p^2*(1-p) ∧ 0 < 1-4*p+2*p^2 := by
  let k := 1-Real.sqrt 2/2
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have k0 : 0 < k := by unfold k; nlinarith
  have k1 : k < 1/2 := by unfold k; nlinarith [Real.sqrt_nonneg 2]
  have e : k^2*(1-k) = aT*(1-2*k) := by
    unfold k aT
    linear_combination (Real.sqrt 2/8 - 1/4)*sq
  let f := fun p : ℝ => p^2*(1-p) - x*(1-2*p)
  have kf : 0 < f k := by unfold f; rw [e]; nlinarith
  obtain ⟨p,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc k0.le
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f 0) (f k) from ⟨by unfold f; linarith,kf.le⟩)
  have pk := hi.lt_of_ne (by intro u; rw [u] at eq; linarith)
  unfold f at eq
  refine ⟨p,⟨lo.lt_of_ne (by intro u; rw [← u] at eq; linarith),hi.trans k1.le⟩,by linarith,?_⟩
  have sk : 1-4*k+2*k^2 = 0 := by unfold k; linarith
  nlinarith [mul_pos (sub_pos.mpr pk) (show 0 < 2-k-p by linarith)]

theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)/a^2 ≤ 1/b-1/a := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

theorem peaksH {x p : ℝ} (hx : 0 < x) (hp : p ∈ probs) (e : x*(1-p) = p^2) :
    peak (dh x 1) ≤ (1-p)*decayAt (x*(1-p)) (p*(1-p)) ∧
    peak (dM x 1) ≤ (1-p)*decayAt (x*(1-p)^2) (p*(1-p)) := by
  have a := hp.1
  have b : 0 < 1-p := by linarith [hp.2]
  have h (y : ℝ) (hy : y ∈ probs) : (p-y)/(1-p) ≤ x/y-x/p := by
    calc
      _ = x*((p-y)/p^2) := by field_simp; linear_combination (y-p)*e
      _ ≤ x*(1/y-1/p) := mul_le_mul_of_nonneg_left (tangent a hy.1) hx.le
      _ = _ := by ring
  constructor
  · unfold dh
    simpa only [decayAt,mul_one,neg_div,mul_div_mul_right _ _ b.ne'] using
      peak_upper hp (fun y => x/y) h
  · have d (y : ℝ) (hy : y ∈ probs) :
        (p-y)/(1-p) ≤ (1-y)*x/y-(1-p)*x/p := by
      refine (h y hy).trans_eq ?_
      have := hy.1
      field_simp; ring
    have e' : x*(1-p)^2/(p*(1-p)) = (1-p)*x/p := by field_simp
    unfold dM
    simpa only [decayAt,mul_one,neg_div,e'] using peak_upper hp (fun y => (1-y)*x/y) d

theorem peaksT {x p : ℝ} (hx : 0 < x) (hp : p ∈ probs) (e : x*(1-2*p) = p^2*(1-p)) :
    peak (dT x 1) ≤ (1-p)*decayAt x (p*(1-p)) := by
  have a := hp.1
  have b : 0 < 1-p := by linarith [hp.2]
  unfold dT
  simp only [decayAt,mul_one,neg_div]
  apply peak_upper hp (fun y => x/(y*(1-y)))
  intro y hy
  have c := hy.1
  have d : 0 < 1-y := by linarith [hy.2]
  calc
    _ = x*((p-y)/p^2+((1-p)-(1-y))/(1-p)^2) := by
      field_simp
      linear_combination (y-p)*e
    _ ≤ x*((1/y-1/p)+(1/(1-y)-1/(1-p))) :=
      mul_le_mul_of_nonneg_left (add_le_add (tangent a c) (tangent b d)) hx.le
    _ = _ := by field_simp; ring

end Mixing.PathData
