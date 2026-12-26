module

public import Mixing.Hitting

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

structure Times : Prop where
  pos : 0 < C.T
  commute : ∀ x y, C.H x y + C.H y x ≤ C.T
  maxHit : ∀ x y, C.H x y ≤ C.h
  maxMean : ∀ x, C.Hpi x ≤ C.M
  hit : C.T ≤ 2 * C.h
  mean : C.T ≤ 4 * C.M
  osc : ∀ (f : C.V → ℝ) (x y : C.V), (f x - f y)^2 ≤
    C.R.E (fun z => f z * C.R.L f z) * C.T

/-- Resistances from the first-step equations, without presupposing a Green kernel. -/
theorem times : C.Times := by
  have hm := C.hit_system
  have ht := Coal.commuteTime_lt_top C.irr
  have hf (x y : C.V) := (Coal.hitTime_le_commuteTime C.R x y).trans_lt ht
  have hn (x y : C.V) : Coal.hitTime C.R x y ≠ ⊤ := (le_self_add.trans_lt (hf x y)).ne
  have teq : C.T = ⨆ x, ⨆ y, C.H x y + C.H y x := by
    unfold T Coal.commuteTime H
    rw [ENNReal.toReal_iSup (fun x => (le_iSup
      (fun a => ⨆ b, Coal.hitTime C.R a b + Coal.hitTime C.R b a) x |>.trans_lt ht).ne)]
    congr 1
    funext x
    rw [ENNReal.toReal_iSup fun y => (hf x y).ne]
    simp only [ENNReal.toReal_add (hn _ _) (hn _ _)]
  have pair (x y : C.V) : C.H x y + C.H y x ≤ C.T := by
    rw [teq]
    exact (le_ciSup (Set.finite_range (fun b => C.H x b + C.H b x)).bddAbove y).trans
      (le_ciSup (Set.finite_range (fun a => ⨆ b, C.H a b + C.H b a)).bddAbove x)
  have maxH (x y : C.V) : C.H x y ≤ C.h :=
    (le_ciSup (Set.finite_range (C.H x)).bddAbove y).trans
      (le_ciSup (Set.finite_range (fun a => ⨆ b, C.H a b)).bddAbove x)
  have maxM (x : C.V) : C.Hpi x ≤ C.M := le_ciSup (Set.finite_range C.Hpi).bddAbove x
  have key (x y : C.V) (a : ℝ) (f : C.V → ℝ) :
      C.R.E (fun z => f z * C.R.L (fun w => C.H w x + a * C.H w y) z) =
        (C.R.E f - f x) + a * (C.R.E f - f y) := by
    simp_rw [C.R.L_add, C.R.L_smul, mul_add, mul_left_comm (f _) a]
    rw [C.R.E_add, C.R.E_smul, hm.form_eq, hm.form_eq]
  refine ⟨?_, pair, maxH, maxM, ?_, ?_, ?_⟩
  · let _ : Nontrivial C.V := Fintype.one_lt_card_iff_nontrivial.mp C.size
    exact ENNReal.toReal_pos (Coal.commuteTime_pos C.R).ne' ht.ne
  · rw [teq]
    exact ciSup_le fun x => ciSup_le fun y => by linarith [maxH x y, maxH y x]
  · rw [teq]
    refine ciSup_le fun x => ciSup_le fun y => ?_
    have e := C.R.form_nonneg (fun z => C.H z x + 1 * C.H z y)
    rw [key, C.R.E_add, C.R.E_smul, hm.diag, hm.diag] at e
    have hx := maxM x
    have hy := maxM y
    unfold Hpi at hx hy
    linarith
  · intro f x y
    have e := C.R.form_sq_le f (fun z => C.H z x + (-1) * C.H z y)
    rw [key, key, hm.diag, hm.diag] at e
    convert e.trans (mul_le_mul_of_nonneg_left (show _ ≤ C.T by
      linarith [pair x y]) (C.R.form_nonneg f)) using 1
    ring

end Mixing.Chain
