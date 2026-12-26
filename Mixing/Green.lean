module

public import Mixing.Expansion

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain

variable (C : Chain)
def green (x : C.V) (j : C.V) := C.f j x / C.l j

structure GreenFacts : Prop where
  hit : ∀ x y, C.H y x = C.Hpi x - C.synth (C.green x) y
  mean : ∀ x, C.Hpi x = ∑ j ∈ C.modes, (C.f j x)^2 / C.l j
  commute : ∀ x y, (∑ j ∈ C.modes, (C.f j x - C.f j y)^2 / C.l j) = C.H x y + C.H y x

/-- Formula (5.2). Project the actual hitting function onto each nonconstant mode. -/
theorem greenFacts : C.GreenFacts := by
  have proj (x j : C.V) (hj : j ∈ C.modes) :
      C.coeff (fun z => C.H z x) j = -C.green x j := by
    have e := C.hit_system.form_eq x (C.f j)
    rw [C.R.form_symm, C.modeFacts.centered j hj] at e
    simp_rw [C.basisData.eigen, mul_left_comm (C.H _ x) (C.l j), mul_comm (C.H _ x) (C.f j _)] at e
    rw [C.R.E_smul] at e
    unfold green coeff
    rw [← neg_div, eq_div_iff (C.modeFacts.pos j hj).ne']
    linarith
  have hit (x y : C.V) : C.H y x = C.Hpi x - C.synth (C.green x) y := by
    refine (C.expansion.full (fun z => C.H z x) y).trans ?_
    change C.Hpi x + _ = _
    rw [sub_eq_add_neg, synth, synth, ← sum_neg_distrib]
    exact congrArg (C.Hpi x + ·) (sum_congr rfl fun j hj => by rw [proj x j hj, neg_mul])
  have mean (x : C.V) : C.Hpi x = ∑ j ∈ C.modes, (C.f j x)^2 / C.l j := by
    have eq := hit x x
    rw [C.hit_system.diag] at eq
    exact (sub_eq_zero.mp eq.symm).trans (sum_congr rfl fun j _ => by unfold green; ring)
  refine ⟨hit, mean, ?_⟩
  intro x y
  rw [hit y x, hit x y, mean, mean]
  unfold synth green
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end Mixing.Chain
