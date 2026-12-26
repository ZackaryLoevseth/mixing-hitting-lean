module

public import Mixing.HitScalar

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- Average the exact hitting equation with a nonnegative weight. -/
theorem hit_test (x : C.V) (G : C.V → ℝ) (a : ℝ) (hG : ∀ z, G z ≤ a) :
    ∑ j ∈ C.modes, ((a-C.R.E G)*(C.f j x)^2 + C.coeff G j * C.f j x) / C.l j ≤
      (a-C.R.E G)*C.h := by
  have bound : C.R.E (fun z => C.Hpi x * (a-G z) - a*C.synth (C.green x) z +
      C.synth (C.green x) z * G z) ≤ C.R.E (fun z => C.h * (a-G z)) := by
    apply C.R.E_mono
    intro z
    have le := mul_le_mul_of_nonneg_right (C.times.maxHit z x) (sub_nonneg.mpr (hG z))
    rw [C.greenFacts.hit] at le
    linarith
  rw [C.R.E_add, C.R.E_sub, C.R.E_smul, C.R.E_sub, C.R.E_const, C.R.E_smul,
    C.expansion.mean, mul_zero, sub_zero, C.expansion.dual, C.R.E_smul, C.R.E_sub,
    C.R.E_const, C.greenFacts.mean, sum_mul, ← sum_add_distrib, mul_comm C.h] at bound
  refine le_trans (le_of_eq ?_) bound
  exact sum_congr rfl fun j _ => by unfold green; ring

theorem weighted_hit (x : C.V) (F : C.V → ℝ) (t m b θ δ w : ℝ)
    (hf : ∀ z, F z ≤ 1) (hx : ∀ z, C.evolve t F z ≤ m)
    (hb : b = 1-C.R.E F) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hw : w = θ*m + δ*b) :
    ∑ j ∈ C.modes, (w*(C.f j x)^2 + C.coeff F j * (θ*C.q t j + δ) * C.f j x) / C.l j
      ≤ w*C.h := by
  have f := C.hit_test x F 1 hf
  have g := C.hit_test x (C.evolve t F) m hx
  rw [show C.R.E (C.evolve t F) = 0 from C.expansion.mean _, sub_zero] at g
  have le := add_le_add (mul_le_mul_of_nonneg_left g hθ) (mul_le_mul_of_nonneg_left f hδ)
  rw [mul_sum, mul_sum, ← sum_add_distrib] at le
  subst w b
  refine le_trans (le_of_eq ?_) (le.trans_eq (by ring))
  refine sum_congr rfl fun j hj => ?_
  unfold evolve
  rw [C.expansion.project _ j hj]
  ring
end Mixing.Chain
