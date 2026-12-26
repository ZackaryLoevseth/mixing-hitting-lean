module

public import Mixing.Gap

@[expose] public section

noncomputable section
open Finset Matrix
namespace Mixing.Chain
variable (C : Chain)

def q (t : ℝ) (j : C.V) := Real.exp (-C.l j * t)
def synth (a : C.V → ℝ) (x : C.V) := ∑ j ∈ C.modes, a j * C.f j x

/-- Formula (5.1), from the actual matrix exponential in the statement. -/
theorem kernel (t : ℝ) (x y : C.V) :
    C.P t x y / C.pi y = 1 + C.synth (fun j => C.q t j * C.f j x) y := by
  let F : Matrix C.V C.V ℝ := Matrix.of fun a j => C.f j a
  let G : Matrix C.V C.V ℝ := Matrix.of fun j a => C.f j a * C.pi a
  have FG : F * G = 1 := by
    ext a b
    simp only [F, G, Matrix.mul_apply, Matrix.of_apply, ← mul_assoc, C.basisData.row,
      Matrix.one_apply]
  have GF : G * F = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← C.basisData.col i j]
    unfold Coal.Rev.E
    exact sum_congr rfl fun z _ => by simp only [G, F, Matrix.of_apply, pi]; ring
  let W : (Matrix C.V C.V ℝ)ˣ := ⟨F, G, FG, GF⟩
  let v : C.V → ℝ := fun j => -C.l j * t
  have act : (t • C.Q) * F = F * diagonal v := by
    ext a j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, F, Matrix.of_apply, mul_assoc, ← mul_sum]
    change t * (C.Q *ᵥ C.f j) a = _
    rw [C.basisData.act]
    unfold v
    ring
  have decomp : t • C.Q = (↑W : Matrix C.V C.V ℝ) * diagonal v * (↑(W⁻¹) : Matrix C.V C.V ℝ) := by
    change _ = F * diagonal v * G
    rw [← act, Matrix.mul_assoc, FG, Matrix.mul_one]
  unfold P
  rw [decomp, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change (F * diagonal (NormedSpace.exp v) * G) x y / C.pi y = _
  rw [Matrix.mul_apply, Finset.sum_div]
  have eq (j : C.V) :
      (F * diagonal (NormedSpace.exp v)) x j * G j y / C.pi y =
        C.q t j * C.f j x * C.f j y := by
    rw [Matrix.mul_diagonal, Pi.coe_exp]
    simp only [F, G, Matrix.of_apply, q, v, Real.exp_eq_exp_ℝ]
    have hp : 0 < C.pi y := C.R.pi_pos _
    field_simp
  simp_rw [eq]
  rw [← add_sum_erase _ _ (mem_univ C.base)]
  have hz : C.q t C.base = 1 := by simp [q, C.modeFacts.zero]
  rw [hz, one_mul, C.modeFacts.constant]
  rfl

end Mixing.Chain
