module

public import Mixing.PairBase

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain.PairData
variable {C : Chain} {x y : C.V} {p r : ℝ} (D : C.PairData x y p r)
include D

theorem times : C.tau = 1/r ∧ C.M = (1-p)/(r*p) ∧ C.h = 1/(r*p) ∧
    C.T = 1/(r*p*(1-p)) := by
  have pp := D.pos
  have rp := D.rate
  have pp' : 0 < 1-p := by linarith [D.half]
  have xy : C.H x y = 1/(r*(1-p)) := by
    have e := C.hit_system.step x y D.ne
    simp [Coal.Rev.L, D.all, D.ne, D.xy, C.hit_system.diag] at e
    rw [eq_div_iff (by positivity)]
    linarith
  have yx : C.H y x = 1/(r*p) := by
    have e := C.hit_system.step y x D.ne.symm
    simp [Coal.Rev.L, D.all, D.ne, D.yx, C.hit_system.diag] at e
    rw [eq_div_iff (by positivity)]
    linarith
  have lt : 1/(r*(1-p)) ≤ 1/(r*p) := by field_simp; linarith [D.half]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tau, Coal.kemenyTime_eq C.irr x, D.all, sum_pair D.ne,
      Coal.meanHit_walk C.irr C.hit_system, Coal.meanHit_walk C.irr C.hit_system,
      C.hit_system.diag, ENNReal.ofReal_zero, mul_zero, zero_add, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (C.R.pi_pos y).le, ENNReal.toReal_ofReal
        (C.hit_system.nonneg C.irr x y), D.py, xy]
    field_simp
  · rw [M, D.pairSup]
    simp [Hpi, Coal.Rev.E, D.all, D.ne, D.px, D.py, C.hit_system.diag, xy, yx]
    rw [max_eq_left]
    · field_simp
    · field_simp
      nlinarith [D.half]
  · rw [h, D.pairSup, D.pairSup, D.pairSup, C.hit_system.diag,
      C.hit_system.diag, xy, yx, max_eq_right (by positivity : 0 ≤ 1/(r*(1-p))),
      max_eq_left (by positivity : 0 ≤ 1/(r*p)), max_eq_right lt]
  · have ht := Coal.commuteTime_lt_top C.irr
    have hf (a b : C.V) := (Coal.hitTime_le_commuteTime C.R a b).trans_lt ht
    have hn (a b : C.V) : Coal.hitTime C.R a b ≠ ⊤ := (le_self_add.trans_lt (hf a b)).ne
    have teq : C.T = ⨆ a, ⨆ b, C.H a b + C.H b a := by
      unfold T Coal.commuteTime H
      rw [ENNReal.toReal_iSup (fun a => (le_iSup
        (fun z => ⨆ b, Coal.hitTime C.R z b + Coal.hitTime C.R b z) a |>.trans_lt ht).ne)]
      congr 1
      funext a
      rw [ENNReal.toReal_iSup fun b => (hf a b).ne]
      simp only [ENNReal.toReal_add (hn _ _) (hn _ _)]
    rw [teq, D.pairSup, D.pairSup, D.pairSup, C.hit_system.diag, C.hit_system.diag,
      zero_add, xy, yx, add_comm (1/(r*p)), max_eq_right (by positivity : 0 ≤ 1/(r*(1-p)) + 1/(r*p)),
      max_eq_left (by positivity : 0 ≤ 1/(r*(1-p)) + 1/(r*p)), max_self]
    field_simp
    <;> ring
end Mixing.Chain.PairData
