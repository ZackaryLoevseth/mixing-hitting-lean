module

public import Mixing.Semigroup

@[expose] public section

noncomputable section
open Finset Matrix
namespace Mixing.Chain
variable (C : Chain)

def coeff (g : C.V → ℝ) (j : C.V) := C.R.E (fun z => C.f j z * g z)

structure Expansion : Prop where
  mean : ∀ a, C.R.E (C.synth a) = 0
  project : ∀ a, ∀ j ∈ C.modes, C.coeff (C.synth a) j = a j
  dual : ∀ a g, C.R.E (fun z => C.synth a z * g z) =
    ∑ j ∈ C.modes, a j * C.coeff g j
  norm : ∀ a, C.R.E (fun z => (C.synth a z)^2) = ∑ j ∈ C.modes, (a j)^2
  full : ∀ g x, g x = C.R.E g + C.synth (C.coeff g) x

/-- Fourier expansion and Parseval for the centered subspace. -/
theorem expansion : C.Expansion := by
  have dual (a g : C.V → ℝ) : C.R.E (fun z => C.synth a z * g z) =
      ∑ j ∈ C.modes, a j * C.coeff g j := by
    unfold synth coeff Coal.Rev.E
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by ring
  have project (a : C.V → ℝ) (j : C.V) (hj : j ∈ C.modes) : C.coeff (C.synth a) j = a j := by
    unfold coeff
    simp_rw [mul_comm (C.f j _) (C.synth a _)]
    rw [dual]
    simp only [coeff, C.basisData.col, mul_ite, mul_one, mul_zero, sum_ite_eq', hj, ite_true]
  refine ⟨?_, project, dual, ?_, ?_⟩
  · intro a
    have e := dual a (fun _ => 1)
    simp only [mul_one, coeff] at e
    rw [e]
    exact sum_eq_zero fun j hj => by rw [C.modeFacts.centered j hj, mul_zero]
  · intro a
    simp only [sq, dual]
    exact sum_congr rfl fun j hj => by rw [project a j hj]
  · intro g x
    have eq : g x = ∑ j, C.coeff g j * C.f j x := by
      unfold coeff Coal.Rev.E
      simp only [sum_mul]
      rw [sum_comm]
      calc
        g x = ∑ y, (if x = y then (1 : ℝ) else 0) * g y := by simp
        _ = _ := by
          refine sum_congr rfl fun y _ => ?_
          rw [← C.basisData.row x y, sum_mul]
          exact sum_congr rfl fun j _ => by unfold pi; ring
    rw [← add_sum_erase _ _ (mem_univ C.base)] at eq
    refine eq.trans (congrArg (fun u => u + C.synth (C.coeff g) x) ?_)
    unfold coeff Coal.Rev.E
    rw [sum_mul]
    refine sum_congr rfl fun z _ => ?_
    linear_combination C.R.pi z * g z * C.modeFacts.constant z x
end Mixing.Chain
