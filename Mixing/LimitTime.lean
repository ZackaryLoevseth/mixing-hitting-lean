module

public import Mixing.Ladder

@[expose] public section

noncomputable section
open Matrix Finset
namespace Mixing.Ladder
variable {m : ℕ} (r : ℕ → ℝ)

theorem act (Z : Matrix (State m) (State m) ℝ) (i j : State m) :
    (generator m r 0 * Z) i j = ∑ y, down r i y * (Z y j - Z i j) := by
  simp only [Matrix.mul_apply,generator,of_apply,jump,zero_mul,add_zero,
    sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,
    mul_sub,← Finset.sum_mul]

theorem act_zero (Z : Matrix (State m) (State m) ℝ) (j : State m) :
    (generator m r 0 * Z) 0 j = 0 := by simp [act,down]

theorem act_step (Z : Matrix (State m) (State m) ℝ) (i : Fin m) (j : State m) :
    (generator m r 0 * Z) i.succ j = r (i.val+1)*(Z i.castSucc j - Z i.succ j) := by
  rw [act,sum_eq_single i.castSucc]
  · simp [down]
  · intro z _ hz
    have h : i.succ.val ≠ z.val+1 := by
      intro e
      exact hz (Fin.ext (Nat.add_right_cancel e).symm)
    simp only [down,ite_eq_right h,zero_mul]
  · simp

def fundamental (m : ℕ) (r : ℕ → ℝ) : Matrix (State m) (State m) ℝ :=
  Matrix.of fun i j => if j = 0 then 1 - ∑ l ∈ range i.val, 1 / r (l+1)
    else if j.val ≤ i.val then 1 / r j.val else 0

theorem at_base (j : State m) : fundamental m r 0 j = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj,fundamental]
  have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
  simp [fundamental,hj,h]

theorem inverse_zero (hr : ∀ l, 0 < r l) (m : ℕ) :
    anchor 0 (generator m r 0) * fundamental m r = 1 := by
  ext i j
  rw [anchor_mul,at_base,Matrix.one_apply]
  induction i using Fin.cases with
  | zero => simp [act_zero,eq_comm]
  | succ i =>
    rw [act_step]
    have ne := (hr (i.val+1)).ne'
    by_cases jz : j = 0
    · subst j
      simp only [fundamental,of_apply,ite_true,Fin.val_castSucc,Fin.val_succ,sum_range_succ,
        Fin.succ_ne_zero,ite_false]
      field_simp
      <;> ring
    by_cases ij : i.succ = j
    · subst j
      simp [fundamental,ne]
    have e : j.val ≤ i.succ.val ↔ j.val ≤ i.castSucc.val := by
      have h : i.val+1 ≠ j.val := fun he => ij (Fin.ext he)
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega
    simp only [fundamental,of_apply,ite_eq_right jz,ite_eq_right ij,e,sub_self,mul_zero,sub_zero]

def time (m : ℕ) (r : ℕ → ℝ) (p : ℝ) := Matrix.trace (anchor 0 (generator m r p))⁻¹ - 1

theorem time_zero (hr : ∀ l, 0 < r l) (m : ℕ) :
    time m r 0 = ∑ l ∈ range m, 1 / r (l+1) := by
  rw [time,inv_eq_right_inv (inverse_zero r hr m),Matrix.trace,
    Fin.sum_univ_succ,← Fin.sum_univ_eq_sum_range]
  simp [Matrix.diag,fundamental]

theorem time_cont (hr : ∀ l, 0 < r l) (m : ℕ) : ContinuousAt (time m r) 0 := by
  let A := fun p => anchor 0 (generator m r p)
  have hA : Continuous A := continuous_const.sub (cont_gen m r)
  have hdet : (A 0).det ≠ 0 := (Matrix.isUnit_det_of_right_inverse (inverse_zero r hr m)).ne_zero
  have hi := continuousAt_matrix_inv (A 0) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have q : ContinuousAt (fun p => (A p)⁻¹) 0 := hi.comp hA.continuousAt
  have ht : Continuous (fun M : Matrix (State m) (State m) ℝ => M.trace) := continuous_id.matrix_trace
  exact (ht.continuousAt.comp q).sub continuousAt_const

end Mixing.Ladder

