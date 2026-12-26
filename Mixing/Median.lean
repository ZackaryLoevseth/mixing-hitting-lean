module

public import Mixing.PoissonBounds

@[expose] public section

noncomputable section
open Finset
namespace Mixing

def mass (k j : ℕ) := (k:ℝ)^j/j.factorial

theorem mass_step {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    mass k (j+1) = mass k j * (k/(j+1:ℝ)) := by
  unfold mass
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  <;> ring

theorem reflected {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    mass k (k-1-j) ≤ mass k (k+j) := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  induction j with
  | zero =>
    simp only [Nat.sub_zero,Nat.add_zero]
    have e := mass_step hk (k-1)
    rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one,sub_add_cancel,
      div_self pk.ne',mul_one] at e
    exact e.ge
  | succ j ih =>
    have e := mass_step hk (k-1-(j+1))
    rw [show k-1-(j+1)+1 = k-1-j by omega] at e
    have l := ih (by omega)
    rw [e] at l
    rw [← Nat.add_assoc,mass_step hk]
    have h₁ : ↑(k-1-(j+1)) + (1:ℝ) = (k:ℝ)-(j+1:ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub hk,Nat.cast_add,Nat.cast_one]
      ring
    rw [h₁] at l
    have hp : 0 < (k:ℝ)-(j+1:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
    have e₂ : 1 ≤ k/((k:ℝ)-(j+1)) * (k/((k+j:ℕ)+1:ℝ)) := by
      rw [← mul_div_mul_comm,le_div_iff₀ (mul_pos hp (by positivity)),Nat.cast_add]
      nlinarith [sq_nonneg ((j:ℝ)+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (k:ℝ)/((k+j:ℕ)+1:ℝ)))
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by unfold mass; positivity) e₂

theorem S_median (k : ℕ) (hk : 1 ≤ k) : S k 1 ≤ 1/2 := by
  have e : seriesPart k k ≤ ∑ i ∈ range k, mass k (k+i) := by
    change (∑ i ∈ range k, mass k i) ≤ _
    rw [← sum_range_reflect]
    refine sum_le_sum fun i hi => ?_
    exact reflected hk (mem_range.mp hi)
  have b : seriesPart k k + ∑ i ∈ range k, mass k (k+i) ≤ Real.exp k := by
    simpa only [seriesPart,mass,sum_range_add] using
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) k) (k+k)
  rw [erlang_formula k hk 1 zero_le_one,mul_one,Real.exp_neg,inv_mul_eq_div,
    div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  change seriesPart k k * 2 ≤ 1 * Real.exp k
  linarith
end Mixing

