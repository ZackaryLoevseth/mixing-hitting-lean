module

public import Mixing.Basis
public import Mixing.Resistance

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

structure ModeFacts : Prop where
  zero : C.l C.base = 0
  constant : ∀ x y, C.f C.base x * C.f C.base y = 1
  pos : ∀ j ∈ C.modes, 0 < C.l j
  centered : ∀ j ∈ C.modes, C.R.E (C.f j) = 0
  norm : ∀ j, C.R.E (fun z => (C.f j z)^2) = 1
  energy : ∀ j, C.R.E (fun z => C.f j z * C.R.L (C.f j) z) = C.l j

/-- Irreducibility makes the constant eigenspace one dimensional. -/
theorem modeFacts : C.ModeFacts := by
  have b := C.basisData
  have norm (j : C.V) : C.R.E (fun z => (C.f j z)^2) = 1 := by
    simp only [sq, b.col, ite_true]
  have energy (j : C.V) : C.R.E (fun z => C.f j z * C.R.L (C.f j) z) = C.l j := by
    simp_rw [b.eigen, mul_left_comm (C.f j _) (C.l j)]
    rw [C.R.E_smul, b.col, ite_eq_left rfl, mul_one]
  have nn (j : C.V) : 0 ≤ C.l j := energy j ▸ C.R.form_nonneg (C.f j)
  have low (j : C.V) : C.l C.base ≤ C.l j := by
    change C.B_hermitian.eigenvalues₀ (C.idx.symm (C.idx C.zeroIdx.rev)) ≤
      C.B_hermitian.eigenvalues₀ (C.idx.symm j)
    rw [Equiv.symm_apply_apply]
    apply C.B_hermitian.eigenvalues₀_antitone
    rw [← Fin.rev_le_rev, Fin.rev_rev]
    exact Nat.zero_le _
  have em (j : C.V) : C.l j * C.R.E (C.f j) = 0 := by
    rw [← C.R.E_smul]
    rw [← show C.R.L (C.f j) = (fun x => C.l j * C.f j x) from funext (b.eigen j)]
    exact C.R.E_L _
  have zero : C.l C.base = 0 := by
    by_contra h
    have allzero (j : C.V) : C.R.E (C.f j) = 0 :=
      (mul_eq_zero.mp (em j)).resolve_left (lt_of_lt_of_le
        (lt_of_le_of_ne (nn C.base) (Ne.symm h)) (low j)).ne'
    obtain ⟨x⟩ := (inferInstance : Nonempty C.V)
    have bad : (1 : ℝ) = 0 := by
      calc
        1 = ∑ y, ∑ j, C.f j x * C.f j y * C.pi y := by simp [b.row]
        _ = ∑ j, C.f j x * C.R.E (C.f j) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          unfold Coal.Rev.E
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by unfold pi; ring
        _ = 0 := by simp [allzero]
    exact one_ne_zero bad
  have const (j : C.V) (hj : C.l j = 0) (x : C.V) :
      C.f j x = C.R.E (C.f j) := by
    have e := C.hit_system.form_eq x (C.f j)
    rw [C.R.form_symm] at e
    simp only [b.eigen, hj, zero_mul, mul_zero, C.R.E_const] at e
    linarith
  have prod (i j : C.V) (hi : C.l i = 0) (hj : C.l j = 0) :
      C.R.E (C.f i) * C.R.E (C.f j) = if i = j then 1 else 0 := by
    have e := b.col i j
    simp only [const i hi, const j hj, C.R.E_const] at e
    exact e
  have nz (j : C.V) (hj : C.l j = 0) : C.R.E (C.f j) ≠ 0 := by
    have e := prod j j hj hj
    simp only [ite_true] at e
    intro h
    rw [h, zero_mul] at e
    exact zero_ne_one e
  have pos (j : C.V) (hj : j ∈ C.modes) : 0 < C.l j := by
    refine lt_of_le_of_ne (nn j) fun h => ?_
    have e := prod j C.base h.symm zero
    rw [ite_eq_right (ne_of_mem_erase hj)] at e
    exact mul_ne_zero (nz j h.symm) (nz _ zero) e
  refine ⟨zero, ?_, pos, fun j hj => (mul_eq_zero.mp (em j)).resolve_left (pos j hj).ne',
    norm, energy⟩
  intro x y
  rw [const _ zero x, const _ zero y, prod _ _ zero zero, ite_eq_left rfl]

end Mixing.Chain
