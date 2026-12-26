module

public import Mixing.ThreePath

@[expose] public section

noncomputable section
open Finset
namespace Mixing.PathData
variable {C : Chain} {i j k : C.V} {a b c r s : ℝ} (D : PathData C i j k a b c r s)
include D

theorem hits :
    C.H i j = a*r ∧ C.H k j = c*s ∧ C.H j i = (b+c)*r ∧ C.H j k = (a+b)*s ∧
    C.H i k = a*r+(a+b)*s ∧ C.H k i = c*s+(b+c)*r := by
  have ha := D.ha
  have hb := D.hb
  have hc := D.hc
  have hr := D.hr
  have hs := D.hs
  have L (x) (h : i ≠ x) : C.H i x - C.H j x = a*r := by
    have u := C.hit_system.step i x h
    rw [D.left,div_eq_iff (by positivity),one_mul] at u
    exact u
  have R (x) (h : k ≠ x) : C.H k x - C.H j x = c*s := by
    have u := C.hit_system.step k x h
    rw [D.right,div_eq_iff (by positivity),one_mul] at u
    exact u
  have u := C.hit_system.step j i D.ij.symm
  have v := C.hit_system.step j k D.jk
  rw [D.mid,C.hit_system.diag,sub_zero,← neg_sub (C.H k i),R i D.ik.symm] at u
  rw [D.mid,C.hit_system.diag,sub_zero,← neg_sub (C.H i k),L k D.ik] at v
  field_simp at u v
  have u' := L j D.ij
  have v' := R j D.jk.symm
  rw [C.hit_system.diag] at u' v'
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith [L k D.ik],
    by linarith [R i D.ik.symm]⟩

theorem commute : C.T = 1 := by
  have ht := Coal.commuteTime_lt_top C.irr
  have hf (x y : C.V) := (Coal.hitTime_le_commuteTime C.R x y).trans_lt ht
  have hn (x y : C.V) : Coal.hitTime C.R x y ≠ ⊤ := (le_self_add.trans_lt (hf x y)).ne
  have teq : C.T = ⨆ x, ⨆ y, C.H x y + C.H y x := by
    unfold Chain.T Coal.commuteTime Chain.H
    rw [ENNReal.toReal_iSup (fun x => (le_iSup
      (fun a => ⨆ b, Coal.hitTime C.R a b + Coal.hitTime C.R b a) x |>.trans_lt ht).ne)]
    congr 1
    funext x
    rw [ENNReal.toReal_iSup fun y => (hf x y).ne]
    simp only [ENNReal.toReal_add (hn _ _) (hn _ _)]
  obtain ⟨u,v,w,z,e,f⟩ := D.hits
  have m := congrArg (· * r) D.mass
  have n := congrArg (· * s) D.mass
  have l := D.length
  refine le_antisymm ?_ (by linarith [C.times.commute i k])
  rw [teq]
  refine ciSup_le fun x => ciSup_le fun y => ?_
  rcases D.cases x with rfl|rfl|rfl <;> rcases D.cases y with rfl|rfl|rfl <;>
    simp only [C.hit_system.diag,u,v,w,z,e,f] <;> linarith [D.hr,D.hs]

theorem maxima (h : a+b ≤ c) :
    C.h = c*s+(b+c)*r ∧ C.M = (b+c)^2*r+c^2*s := by
  have ha := D.ha
  have hb := D.hb
  have hc := D.hc
  have hr := D.hr
  have hs := D.hs
  obtain ⟨u,v,w,z,e,f⟩ := D.hits
  have ur := mul_le_mul_of_nonneg_right (show a ≤ b+c by linarith) hr.le
  have vs := mul_le_mul_of_nonneg_right h hs.le
  constructor
  · refine le_antisymm (ciSup_le fun x => ciSup_le fun y => ?_) (f ▸ C.times.maxHit k i)
    rcases D.cases x with rfl|rfl|rfl <;> rcases D.cases y with rfl|rfl|rfl <;>
      simp only [C.hit_system.diag,u,v,w,z,e,f] <;> linarith [mul_pos ha hr,mul_pos hc hs]
  · have i0 : C.Hpi i = (b+c)^2*r+c^2*s := by
      rw [Chain.Hpi,D.mean,C.hit_system.diag,w,f]; ring
    have j0 : C.Hpi j = a^2*r+c^2*s := by
      rw [Chain.Hpi,D.mean,C.hit_system.diag,u,v]; ring
    have k0 : C.Hpi k = a^2*r+(a+b)^2*s := by
      rw [Chain.Hpi,D.mean,C.hit_system.diag,e,z]; ring
    have ir := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (show a ≤ b+c by linarith) 2) hr.le
    have is' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) hs.le
    refine le_antisymm (ciSup_le fun x => ?_) (i0 ▸ C.times.maxMean i)
    rcases D.cases x with rfl|rfl|rfl <;> linarith
end Mixing.PathData
