module

public import Mixing.VariationH

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem two_exists (p : ℝ) (hp : p ∈ probs) (r : ℝ) (hr : 0 < r) :
    ∃ C, Two C p r := by
  let π : Bool → ℝ := fun z => if z then 1-p else p
  have pos (z : Bool) : 0 < π z := by
    cases z <;> simp [π] <;> linarith [hp.1, hp.2]
  let R : Coal.Rev Bool := {
    pi := π
    q := fun _ y => r * π y
    pi_pos := pos
    pi_sum := by simp [π]
    q_nonneg := fun _ y => (mul_pos hr (pos y)).le
    rev := fun x y => by ring
  }
  let C : Chain := {
    V := Bool
    size := by simp
    R := R
    irr := fun _ y => Relation.ReflTransGen.single (mul_pos hr (pos y))
  }
  refine ⟨C, hp, hr, ?_, false, true, ?_, rfl, rfl, ?_, ?_⟩
  · change Fintype.card Bool = 2
    simp
  · exact Bool.false_ne_true
  · simp [C, Chain.Q, R, π]
  · simp [C, Chain.Q, R, π]

namespace Chain
variable {C : Chain} {x y : C.V} {p r : ℝ}

structure PairData (C : Chain) (x y : C.V) (p r : ℝ) : Prop where
  pos : 0 < p
  half : p ≤ 1/2
  rate : 0 < r
  ne : x ≠ y
  all : (univ : Finset C.V) = {x,y}
  px : C.R.pi x = p
  py : C.R.pi y = 1-p
  xy : C.R.q x y = r*(1-p)
  yx : C.R.q y x = r*p

theorem pair_data (h : Two C p r) : ∃ x y, C.PairData x y p r := by
  obtain ⟨hp, hr, n, x, y, ne, px, py, xy, yx⟩ := h
  refine ⟨x, y, hp.1, hp.2, hr, ne, ?_, px, py, ?_, ?_⟩
  · symm
    apply Finset.eq_univ_of_card
    change _ = C.n
    rw [n]
    simp [ne]
  · simpa [Q, ne] using xy
  · simpa [Q, ne.symm] using yx

namespace PairData
variable (D : C.PairData x y p r)
include D

theorem cases (z : C.V) : z = x ∨ z = y := by
  have hz := mem_univ z
  rw [D.all] at hz
  simpa using hz

theorem pairSup (g : C.V → ℝ) : (⨆ z, g z) = max (g x) (g y) := by
  refine le_antisymm (ciSup_le fun z => ?_) (max_le (le_ciSup (Set.finite_range g).bddAbove x)
    (le_ciSup (Set.finite_range g).bddAbove y))
  rcases D.cases z with rfl|rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem eigen (j : C.V) (hj : j ∈ C.modes) : C.l j = r := by
  have cent := C.modeFacts.centered j hj
  simp [Coal.Rev.E, D.all, D.ne, D.px, D.py] at cent
  have act (z : C.V) : C.R.L (C.f j) z = r*C.f j z := by
    rcases D.cases z with hz|hz <;> rw [hz] <;>
      simp [Coal.Rev.L, D.all, D.ne, D.xy, D.yx] <;> linarith only [congrArg (r * ·) cent]
  have h := C.modeFacts.energy j
  simp_rw [act, mul_left_comm (C.f j _) r, ← sq] at h
  rw [C.R.E_smul, C.modeFacts.norm, mul_one] at h
  exact h.symm

theorem lam_second : C.lam ⟨1, C.size⟩ = r := by
  let i : Fin C.n := ⟨1, C.size⟩
  have hj : C.idx i.rev ∈ C.modes := by
    refine mem_erase.mpr ⟨fun eq => ?_, mem_univ _⟩
    have eq' : i.rev = C.zeroIdx.rev := C.idx.injective eq
    exact (ne_of_gt (show C.zeroIdx < i from Nat.zero_lt_one)) (by simpa using congrArg Fin.rev eq')
  have e := D.eigen _ hj
  change C.B_hermitian.eigenvalues₀ (C.idx.symm (C.idx i.rev)) = r at e
  rw [Equiv.symm_apply_apply] at e
  exact e

theorem transition (t : ℝ) (a b : C.V) :
    C.P t a b = C.pi b + Real.exp (-r*t)*((if a = b then 1 else 0) - C.pi b) := by
  have e : C.P t a b / C.pi b - 1 =
      Real.exp (-r*t)*(C.P 0 a b / C.pi b - 1) := by
    rw [C.kernel, C.kernel, add_sub_cancel_left, add_sub_cancel_left, synth, synth, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp [q, D.eigen j hj, mul_assoc]
  have e0 : C.P 0 a b = if a = b then 1 else 0 := by simp [P, Matrix.one_apply]
  rw [e0] at e
  have pos : 0 < C.pi b := C.R.pi_pos _
  field_simp at e
  rw [neg_mul]
  linarith
end PairData
end Chain
end Mixing
