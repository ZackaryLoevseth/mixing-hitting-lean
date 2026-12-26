module

public import Mixing.DistanceOrder

@[expose] public section

noncomputable section
open Finset Matrix
namespace Mixing

def anchor {V : Type} [DecidableEq V] (o : V) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of (fun _ y => if y = o then (1 : ℝ) else 0) - A

theorem anchor_mul {V : Type} [DecidableEq V] [Fintype V] (o : V)
    (A Z : Matrix V V ℝ) (x y : V) :
    (anchor o A * Z) x y = Z o y - (A*Z) x y := by
  rw [anchor, Matrix.sub_mul,Matrix.sub_apply,Matrix.mul_apply]
  simp [ite_mul]

theorem Chain.Q_action (C : Chain) (g : C.V → ℝ) (x : C.V) :
    (∑ z, C.Q x z * g z) = -C.R.L g x := by
  simp only [Q,of_apply,Coal.Rev.L,sub_mul,Finset.sum_sub_distrib,ite_mul,
    zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,mul_sub,← Finset.sum_mul]
  ring

theorem Chain.tau_trace (C : Chain) (o : C.V) :
    C.tau = Matrix.trace (anchor o C.Q)⁻¹ - 1 := by
  let Z : Matrix C.V C.V ℝ := Matrix.of fun x y => C.pi y * (1 + C.H o y - C.H x y)
  have eq : anchor o C.Q * Z = 1 := by
    ext x y
    rw [anchor_mul,Matrix.one_apply,Matrix.mul_apply,C.Q_action (fun z => Z z y)]
    have l : C.R.L (fun z => Z z y) x = -C.pi y * C.R.L (fun z => C.H z y) x := by
      unfold Coal.Rev.L
      rw [Finset.mul_sum]
      exact sum_congr rfl fun z _ => by simp only [Z,of_apply]; ring
    rw [l,C.hit_system.L_eq]
    simp only [Z,of_apply,pi,add_sub_cancel_right]
    field_simp [(C.R.pi_pos y).ne']
    <;> ring
  rw [Matrix.inv_eq_right_inv eq,Matrix.trace]
  have h : ∑ i, Z i i = 1 + C.tau := by
    rw [Bridge.kemeny_real C o]
    simp only [Z,of_apply,C.hit_system.diag,sub_zero,mul_add,mul_one,sum_add_distrib,C.R.pi_sum]
  change C.tau = (∑ i, Z i i) - 1
  rw [h]
  ring
end Mixing

