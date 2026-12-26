module

public import Mixing.Levels

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem S_factor (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    S k x = invE * (seriesPart k (k*x) / Real.exp (k*x-1)) := by
  rw [erlang_formula k hk x hx,invE,Real.exp_sub,Real.exp_neg]
  unfold seriesPart
  field_simp

theorem scaled_exp (u : ℝ) :
    Real.exp (u-1) = Real.exp ((u-1)/16) ^ 16 := by
  rw [← Real.exp_natCast_mul]
  push_cast
  congr 1
  ring

def tenUpper (y : ℝ) := seriesPart 10 y + y^10 * (10+1) / ((Nat.factorial 10:ℝ) * 10)

theorem level_below {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ (k*x-1)/16)
    (e : seriesPart k (k*x) < seriesPart 10 ((k*x-1)/16) ^ 16) : level k < x := by
  have b : S k x < invE := by
    rw [S_factor k hk x hx]
    refine mul_lt_of_lt_one_right invE_mem.1 ((div_lt_one (Real.exp_pos _)).mpr ?_)
    rw [scaled_exp]
    have nn : 0 ≤ seriesPart 10 ((k*x-1)/16) := by
      unfold seriesPart
      exact sum_nonneg fun j _ => by positivity
    exact e.trans_le (pow_le_pow_left₀ nn (Real.sum_le_exp_of_nonneg hy 10) _)
  refine ((level_cut k hk hx).mp b.le).lt_of_ne ?_
  intro eq
  rw [← eq,(level_spec k hk).2] at b
  exact lt_irrefl _ b

theorem level_above {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ (k*x-1)/16)
    (hu : (k*x-1)/16 ≤ 1)
    (e : tenUpper ((k*x-1)/16) ^ 16 < seriesPart k (k*x)) : x < level k := by
  rw [← not_le,← level_cut k hk hx,not_le,S_factor k hk x hx]
  refine lt_mul_of_one_lt_right invE_mem.1 ((one_lt_div (Real.exp_pos _)).mpr ?_)
  rw [scaled_exp]
  have bound : Real.exp ((k*x-1)/16) ≤ tenUpper ((k*x-1)/16) := by
    simpa only [tenUpper,seriesPart,Nat.cast_ofNat] using
      Real.exp_bound' hy hu (show 0 < (10:ℕ) by decide)
  exact (pow_le_pow_left₀ (Real.exp_pos _).le bound _).trans_lt e

end Mixing

