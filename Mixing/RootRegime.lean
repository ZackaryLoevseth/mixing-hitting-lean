module

public import Mixing.Certificates

@[expose] public section

noncomputable section
open Finset Set
namespace Mixing

theorem exp_125 : Real.exp (5/4) < 1+2*(5/4) := by
  have e : Real.exp (5/4) = Real.exp ((5/4)/16)^16 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [e]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < (10:ℕ) by decide)) _)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem root_lower {x : ℝ} (hx : 0 < x) (he : Real.exp x = 1+2*x) :
    5/4 < x := by
  by_contra! h
  let a := x/(5/4)
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := (div_le_one (by norm_num)).mpr h
  have q := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (5/4:ℝ))
    (sub_nonneg.mpr hu) ha.le (show 1-a+a = 1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,show a*(5/4) = x by unfold a; ring] at q
  have r := mul_lt_mul_of_pos_left exp_125 ha
  unfold a at q r
  linarith

theorem root_increase {x y : ℝ} (hx : 5/4 < x) (hy : x < y) :
    Real.exp x - (1+2*x) < Real.exp y - (1+2*y) := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hy
    Real.continuous_exp.continuousOn (fun t _ => Real.hasDerivAt_exp t)
  have u := Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr (show 1 < t by linarith [ht.1]))
  rw [h,lt_div_iff₀ (sub_pos.mpr hy)] at u
  linarith

theorem root_unique : ∃! x : ℝ, 0 < x ∧ Real.exp x = 1+2*x := by
  have hi : 1+2*2 < Real.exp 2 := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  let f := fun t : ℝ => Real.exp t - (1+2*t)
  have cf : Continuous f := by unfold f; fun_prop
  have v : (0:ℝ) ∈ Icc (f (5/4)) (f 2) := ⟨(sub_neg.mpr exp_125).le,(sub_pos.mpr hi).le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (5/4:ℝ) ≤ 2) cf.continuousOn v
  have px : 0 < x := by linarith [hx.1]
  have e : Real.exp x = 1+2*x := sub_eq_zero.mp he
  refine ⟨x,⟨px,e⟩,?_⟩
  rintro y ⟨py,ey⟩
  rcases lt_trichotomy y x with lt|eq|gt
  · linarith [root_increase (root_lower py ey) lt]
  · exact eq
  · linarith [root_increase (root_lower px e) gt]

theorem S_one {x : ℝ} (hx : 0 ≤ x) : S 1 x = Real.exp (-x) := by
  rw [erlang_formula _ le_rfl _ hx]
  simp

theorem S_two {x : ℝ} (hx : 0 < x) :
    S 2 x = Real.exp (-(2*x)) * (1+2*x) := by
  rw [erlang_formula _ (by decide) _ hx.le]
  norm_num [Finset.sum_range_succ]

theorem S_three {x : ℝ} (hx : 5/4 < x) : S 3 x ≤ S 2 x := by
  have px : 0 < x := by linarith
  have r : 1+3*x+(3*x)^2/2 ≤ Real.exp x * (1+2*x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg px.le 5)
      (by positivity : 0 ≤ 1+2*x))
    norm_num [Finset.sum_range_succ,Nat.factorial]
    have p : 0 ≤ -2 + 7/6*x + 3/8*x^2 + 1/12*x^3 := by
      nlinarith [sq_nonneg (x-5/4),pow_pos px 3]
    linarith only [mul_nonneg (sq_nonneg x) p]
  rw [erlang_formula 3 (by decide) x px.le,S_two px,
    show -(2*x) = -(3*x)+x by ring,Real.exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  norm_num [Finset.sum_range_succ,Nat.factorial] at *
  exact r

theorem S_first {x y : ℝ} (hx : 0 < x) (he : Real.exp x = 1+2*x) (hy : x ≤ y)
    (k : ℕ) (hk : 1 ≤ k) : S k y ≤ Real.exp (-y) := by
  have low := root_lower hx he
  have py := hx.trans_le hy
  have y₀ := low.trans_le hy
  have h₂ : S 2 y ≤ Real.exp (-y) := by
    have e : 1+2*y ≤ Real.exp y := by
      rcases hy.eq_or_lt with rfl|lt
      · exact he.ge
      · linarith [root_increase low lt]
    rw [S_two py,show -y = -(2*y)+y by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le
  by_cases h : k ≤ 2
  · interval_cases k
    · exact (S_one py.le).le
    · exact h₂
  have h₃ : 3 ≤ k := by omega
  induction k,h₃ using Nat.le_induction with
  | base => exact (S_three y₀).trans h₂
  | succ k hₖ ih =>
    cases k with
    | zero => omega
    | succ n =>
      have hn : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have b : AHT.last n ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact (AHT.S_decrease n (by linarith : 1+AHT.last n < y)).le.trans (ih (by omega) (by omega))

end Mixing

