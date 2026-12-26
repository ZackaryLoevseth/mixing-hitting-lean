module

public import Mixing.Modes

@[expose] public section

noncomputable section
open Finset
namespace Mixing

/-- The endpoint argument of Lemma 5.1 for the eigenbasis indexed by the state type. -/
theorem Chain.gap (C : Chain) (j : C.V) (hj : j ∈ C.modes) :
    4 / C.T ≤ C.l j ∧ 2 / C.h ≤ C.l j ∧ 1 / C.M ≤ C.l j := by
  have a := C.modeFacts
  have b := C.times
  obtain ⟨x, _, hx⟩ := exists_max_image univ (C.f j) univ_nonempty
  obtain ⟨y, _, hy⟩ := exists_min_image univ (C.f j) univ_nonempty
  have bound : 0 ≤ C.R.E (fun z =>
      (C.f j x + C.f j y) * C.f j z - (C.f j z)^2 - C.f j x * C.f j y) := by
    apply C.R.E_nonneg
    intro z
    convert mul_nonneg (sub_nonneg.mpr (hx z (mem_univ z)))
      (sub_nonneg.mpr (hy z (mem_univ z))) using 1
    ring
  rw [C.R.E_sub, C.R.E_sub, C.R.E_smul, a.centered j hj, a.norm, C.R.E_const] at bound
  have osc := b.osc (C.f j) x y
  rw [a.energy] at osc
  have four : 4 ≤ C.l j * C.T := by
    linarith [sq_nonneg (C.f j x + C.f j y)]
  refine ⟨(div_le_iff₀ b.pos).mpr four, (div_le_iff₀ (show 0 < C.h by
    linarith [b.hit, b.pos])).mpr ?_, (div_le_iff₀ (show 0 < C.M by
    linarith [b.mean, b.pos])).mpr ?_⟩
  · linarith [mul_le_mul_of_nonneg_left b.hit (a.pos j hj).le]
  · linarith [mul_le_mul_of_nonneg_left b.mean (a.pos j hj).le]

theorem lemma_5_1 : Lemma_5_1 := by
  intro C
  have allgap (i : Fin C.n) (hi : 0 < i.val) :
      4 / C.T ≤ C.lam i ∧ 2 / C.h ≤ C.lam i ∧ 1 / C.M ≤ C.lam i := by
    have hj : C.idx i.rev ∈ C.modes := by
      apply mem_erase.mpr
      refine ⟨fun eq => ?_, mem_univ _⟩
      have eq' : i.rev = C.zeroIdx.rev := C.idx.injective eq
      exact (ne_of_gt (show C.zeroIdx < i from hi)) (by simpa using congrArg Fin.rev eq')
    have e : C.l (C.idx i.rev) = C.lam i := by
      change C.B_hermitian.eigenvalues₀ (C.idx.symm (C.idx i.rev)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [← e]
    exact C.gap _ hj
  exact ⟨fun i hi => (allgap i hi).1, C.times.hit, C.times.mean, fun i hi => (allgap i hi).2⟩

end Mixing
