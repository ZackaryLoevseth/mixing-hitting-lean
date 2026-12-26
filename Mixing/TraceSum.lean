module

public import Mixing.SpectralBound

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.Chain
variable (C : Chain)

/-- Average the hitting formula twice. Normalization of the eigenfunctions removes
their squares, so only reciprocals of the nonconstant eigenvalues remain. -/
theorem tau_modes : C.tau = ∑ j ∈ C.modes, 1 / C.l j := by
  calc
    C.tau = C.R.E (fun _ => C.tau) := (C.R.E_const _).symm
    _ = C.R.E (fun x => ∑ y, C.pi y * C.H x y) :=
      congrArg C.R.E (funext (Bridge.kemeny_real C))
    _ = ∑ y, C.pi y * C.Hpi y := by
      unfold Hpi Coal.Rev.E
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by unfold pi; ring
    _ = _ := by
      simp_rw [C.greenFacts.mean, mul_sum, ← mul_div_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_div]
      exact congrArg (· / C.l j) (C.modeFacts.norm j)

theorem tau_asc : C.tau = ∑ i : Fin (C.n-1), 1 / C.ascRate i.val := by
  let f := fun j : ℕ => 1 / C.ascRate (j-1)
  calc
    _ = ∑ j, 1 / C.l j := by
      rw [← add_sum_erase _ _ (mem_univ C.base), C.modeFacts.zero, div_zero, zero_add]
      exact C.tau_modes
    _ = ∑ i : Fin C.n, 1 / C.l (C.idx i.rev) :=
      ((Fin.revPerm.trans C.idx).sum_comp (fun j => 1 / C.l j)).symm
    _ = ∑ i : Fin C.n, if i.val = 0 then 0 else f i.val := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.val = 0
      · rw [ite_eq_left h, show i = C.zeroIdx from Fin.ext h]
        change 1 / C.l C.base = 0
        rw [C.modeFacts.zero, div_zero]
      · rw [ite_eq_right h, ← C.rate_idx]
        unfold f
        rw [C.asc_lam i h, rate, dite_eq_left i.rev.isLt]
        rfl
    _ = _ := by
      rw [Bridge.skip_zero _ (le_trans (by decide : 1 ≤ 2) C.size) f]
      simp [f]

theorem tau_pos : 0 < C.tau := by
  have hn : 2 ≤ C.n := C.size
  let i : Fin (C.n-1) := ⟨0, by omega⟩
  rw [C.tau_asc]
  exact sum_pos (fun j _ => one_div_pos.mpr (C.asc_pos j.val)) ⟨i, mem_univ i⟩

def share (i : Fin (C.n-1)) : ℝ := (1 / C.ascRate i.val) / C.tau

theorem share_pos (i : Fin (C.n-1)) : 0 < C.share i :=
  div_pos (one_div_pos.mpr (C.asc_pos _)) C.tau_pos

theorem share_sum : ∑ i, C.share i = 1 := by
  unfold share
  rw [← Finset.sum_div, ← C.tau_asc, div_self C.tau_pos.ne']

end Mixing.Chain

