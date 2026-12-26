module

public import Mixing.Levels

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace Mixing

theorem poisson_upper (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) : S k x ≤ 1/x := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  let y := (k:ℝ)*x
  have hy : 0 < y := mul_pos pk hx
  have h : x * seriesPart k y ≤ Real.exp y := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg hy.le (k+1))
    rw [sum_range_succ',seriesPart,mul_sum]
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine sum_le_sum fun j hj => ?_
    have q : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from mem_range.mp hj)
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    <;> nlinarith [mul_le_mul_of_nonneg_right q hx.le]
  rw [erlang_formula k hk x hx.le,le_div_iff₀ hx]
  change Real.exp (-y) * seriesPart k y * x ≤ 1
  rw [Real.exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _),one_mul,
    mul_comm]
  exact h

theorem series_limit (y : ℝ) : Tendsto (fun m => seriesPart m y) atTop (𝓝 (Real.exp y)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp y).tendsto_sum_nat

theorem poisson_lower (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    1 - S k x ≤ (x * Real.exp (1-x))^k := by
  let y := (k:ℝ)*x
  have hy : 0 ≤ y := by unfold y; positivity
  have h : Real.exp y ≤ seriesPart k y + x^k * Real.exp k := by
    apply le_of_tendsto (series_limit y)
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
    unfold seriesPart
    rw [sum_range_add]
    apply add_le_add_right
    have bound : ∑ i ∈ range r,(k:ℝ)^(k+i)/(k+i).factorial ≤ Real.exp k := by
      apply le_trans _ (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k+r))
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ x^k))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold y
    rw [mul_pow,← mul_div_assoc,mul_comm (x^k)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hu.le (by omega)) (by positivity)) (by positivity)
  rw [erlang_formula k hk x hx.le,mul_pow,← Real.exp_natCast_mul,
    mul_sub,mul_one,Real.exp_sub,Real.exp_neg,inv_mul_eq_div,← mul_div_assoc]
  change 1-seriesPart k y / Real.exp y ≤ x^k * Real.exp k / Real.exp y
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (Real.exp_pos _),one_mul]
  linarith

end Mixing

