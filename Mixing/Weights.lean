module

public import Mixing.UniformM

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

def weight (t : ℝ) (x y : C.V) :=
  C.pi y * (C.k t x - C.synth (C.amp t x) y)

structure WeightFacts (t : ℝ) (x : C.V) : Prop where
  nn : ∀ y, 0 ≤ C.weight t x y
  mass : ∑ y, C.weight t x y = C.k t x
  first : ∀ j ∈ C.modes, ∑ y, C.weight t x y * (C.f j x - C.f j y) =
    C.f j x * (C.k t x + C.q t j)

/-- The nonnegative weights and their exact first moments used in (1.7) and (1.8). -/
theorem weights (t : ℝ) (x : C.V) (hx : ∀ y, C.synth (C.amp t x) y ≤ C.k t x) :
    C.WeightFacts t x := by
  have m : ∑ y, C.weight t x y = C.k t x := by
    change C.R.E (fun y => C.k t x - C.synth (C.amp t x) y) = _
    rw [C.R.E_sub, C.R.E_const, C.expansion.mean, sub_zero]
  refine ⟨fun y => mul_nonneg (C.R.pi_pos y).le (sub_nonneg.mpr (hx y)), m, ?_⟩
  intro j hj
  have v : ∑ y, C.weight t x y * C.f j y = -C.amp t x j := by
    calc
      _ = C.k t x * C.R.E (C.f j) - C.coeff (C.synth (C.amp t x)) j := by
        unfold coeff
        rw [← C.R.E_smul, ← C.R.E_sub]
        unfold Coal.Rev.E
        exact sum_congr rfl fun y _ => by unfold weight pi; ring
      _ = _ := by rw [C.modeFacts.centered j hj, C.expansion.project _ j hj, mul_zero, zero_sub]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, m, v, amp]
  ring
end Mixing.Chain
