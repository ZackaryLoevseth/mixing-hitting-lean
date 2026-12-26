module

public import Mixing.Hitting

@[expose] public section

noncomputable section
open Finset Matrix
namespace Mixing.Chain
variable (C : Chain)

def U : Matrix C.V C.V ℝ := C.B_hermitian.eigenvectorUnitary
def l : C.V → ℝ := C.B_hermitian.eigenvalues
def f (j x : C.V) := C.U x j / Real.sqrt (C.pi x)
def idx : Fin C.n ≃ C.V := Fintype.equivOfCardEq (Fintype.card_fin _)
def zeroIdx : Fin C.n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) C.size⟩
def base := C.idx C.zeroIdx.rev
def modes : Finset C.V := univ.erase C.base

structure BasisData : Prop where
  col : ∀ i j, C.R.E (fun x => C.f i x * C.f j x) = if i = j then 1 else 0
  row : ∀ x y, ∑ j, C.f j x * C.f j y * C.pi y = if x = y then 1 else 0
  eigen : ∀ j x, C.R.L (C.f j) x = C.l j * C.f j x
  act : ∀ j x, (C.Q *ᵥ C.f j) x = -(C.l j * C.f j x)

/-- The unitary eigenbasis for B, transported back to L²(π). -/
theorem basisData : C.BasisData := by
  have hp (x : C.V) : 0 < C.pi x := C.R.pi_pos x
  have hs (x : C.V) : 0 < Real.sqrt (C.pi x) := Real.sqrt_pos.2 (hp x)
  have square (x : C.V) := Real.sq_sqrt (hp x).le
  have col (i j : C.V) : ∑ x, C.U x i * C.U x j = if i = j then 1 else 0 := by
    have e : C.Uᴴ * C.U = 1 := Unitary.coe_star_mul_self C.B_hermitian.eigenvectorUnitary
    simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.one_apply] using
      congrArg (fun A : Matrix C.V C.V ℝ => A i j) e
  have row (x y : C.V) : ∑ i, C.U x i * C.U y i = if x = y then 1 else 0 := by
    have e : C.U * C.Uᴴ = 1 := Unitary.coe_mul_star_self C.B_hermitian.eigenvectorUnitary
    simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.one_apply] using
      congrArg (fun A : Matrix C.V C.V ℝ => A x y) e
  have act (j x : C.V) : (C.Q *ᵥ C.f j) x = -(C.l j * C.f j x) := by
    have ev : ∑ y, C.B x y * C.U y j = C.l j * C.U x j :=
      congrFun (C.B_hermitian.mulVec_eigenvectorBasis j) x
    apply mul_left_cancel₀ (hs x).ne'
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc
      _ = -∑ y, C.B x y * C.U y j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [B, Matrix.of_apply, f]
        field_simp [(hs x).ne', (hs y).ne']
        rw [square]
        ring
      _ = _ := by
        rw [ev]
        unfold f
        field_simp [(hs x).ne']
  refine ⟨?_, ?_, ?_, act⟩
  · intro i j
    rw [← col]
    unfold Coal.Rev.E
    refine sum_congr rfl fun x _ => ?_
    change C.pi x * _ = _
    unfold f
    field_simp [(hs x).ne']
    rw [square]
    ring
  · intro x y
    calc
      _ = (∑ i, C.U x i * C.U y i) * (C.pi y / (Real.sqrt (C.pi x) * Real.sqrt (C.pi y))) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun j _ => by unfold f; ring
      _ = _ := by
        rw [row]
        split_ifs with h
        · subst y
          rw [← sq, square, div_self (hp x).ne', one_mul]
        · rw [zero_mul]
  · intro j x
    have a := act j x
    simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, sub_mul, sum_sub_distrib,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at a
    simp only [Coal.Rev.L, mul_sub, sum_sub_distrib, ← Finset.sum_mul]
    linarith

end Mixing.Chain
