module

public import Mixing.UniformH

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- The second moments of the same weights control the squared first moments. -/
theorem quadratic (t : ℝ) (x : C.V) (hw : ∀ y, C.synth (C.amp t x) y ≤ C.k t x)
    (hk : 0 < C.k t x) :
    ∃ j ∈ C.modes, (C.k t x + C.q t j)^2 ≤ C.q t j * (C.k t x * C.T) * C.l j := by
  have w := C.weights t x hw
  let v := fun (j y : C.V) => C.f j x - C.f j y
  have cs (j : C.V) (hj : j ∈ C.modes) :
      (C.f j x)^2 * (C.k t x + C.q t j)^2 ≤
        C.k t x * ∑ y, C.weight t x y * (v j y)^2 := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun y => C.weight t x y * v j y) (f := C.weight t x)
      (g := fun y => C.weight t x y * (v j y)^2)
      (fun y _ => w.nn y) (fun y _ => mul_nonneg (w.nn y) (sq_nonneg _))
      (by intros; exact le_of_eq (by ring))
    unfold v at h
    rw [w.first j hj, mul_pow, w.mass] at h
    exact h
  have sumBound : (∑ j ∈ C.modes, (C.f j x)^2 * ((C.k t x + C.q t j)^2 / C.l j)) ≤
      C.k t x * (C.k t x * C.T) := by
    calc
      _ ≤ ∑ j ∈ C.modes, C.k t x * ∑ y, C.weight t x y * ((v j y)^2 / C.l j) := by
        refine sum_le_sum fun j hj => ?_
        simp only [← mul_div_assoc, ← sum_div]
        exact div_le_div_of_nonneg_right (cs j hj) (C.modeFacts.pos j hj).le
      _ = C.k t x * ∑ y, C.weight t x y * (C.H x y + C.H y x) := by
        rw [← mul_sum, sum_comm]
        refine congrArg (C.k t x * ·) (sum_congr rfl fun y _ => ?_)
        rw [← mul_sum, ← C.greenFacts.commute]
      _ ≤ C.k t x * ∑ y, C.weight t x y * C.T := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) hk.le
        exact mul_le_mul_of_nonneg_left (C.times.commute x y) (w.nn y)
      _ = _ := by rw [← sum_mul, w.mass]
  obtain ⟨j, hj, le⟩ := C.choose_mode t x hk (fun j => (C.k t x + C.q t j)^2 / C.l j)
    (C.k t x * C.T) sumBound
  exact ⟨j, hj, (div_le_iff₀ (C.modeFacts.pos j hj)).mp le⟩
end Mixing.Chain
