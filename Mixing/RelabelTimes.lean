module

public import Mixing.Relabel

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Bridge

theorem commute_real (C : Chain) : C.T = ⨆ x, ⨆ y, C.H x y + C.H y x := by
  have ht := Coal.commuteTime_lt_top C.irr
  have hf (a b : C.V) := (Coal.hitTime_le_commuteTime C.R a b).trans_lt ht
  have hn (a b : C.V) : Coal.hitTime C.R a b ≠ ⊤ := (le_self_add.trans_lt (hf a b)).ne
  unfold Chain.T Coal.commuteTime Chain.H
  rw [ENNReal.toReal_iSup (fun a => (le_iSup
    (fun z => ⨆ b, Coal.hitTime C.R z b + Coal.hitTime C.R b z) a |>.trans_lt ht).ne)]
  congr 1
  funext a
  rw [ENNReal.toReal_iSup fun b => (hf a b).ne]
  simp only [ENNReal.toReal_add (hn _ _) (hn _ _)]

theorem kemeny_real (C : Chain) (x : C.V) : C.tau = ∑ y, C.pi y * C.H x y := by
  rw [Chain.tau, Coal.kemenyTime_eq C.irr x]
  have nn (y : C.V) := C.hit_system.nonneg C.irr x y
  have e : (∑ y, ENNReal.ofReal (C.pi y) * Coal.meanHit (Coal.walkRate C.R) {y} x) =
      ENNReal.ofReal (∑ y, C.pi y * C.H x y) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (C.R.pi_pos _).le (nn y))]
    refine sum_congr rfl fun y _ => ?_
    rw [Coal.meanHit_walk C.irr C.hit_system, ENNReal.ofReal_mul (C.R.pi_pos y).le]
  change (∑ y, ENNReal.ofReal (C.pi y) * Coal.meanHit (Coal.walkRate C.R) {y} x).toReal = _
  rw [e, ENNReal.toReal_ofReal (sum_nonneg (fun y _ => mul_nonneg (C.R.pi_pos _).le (nn y)))]

namespace Labels
variable {C : Chain} {n : ℕ} {D : SecondReading.Chain n} (L : Labels C D)

theorem hitting (i j : Fin n) : SecondReading.H D i j = C.H (L.e i) (L.e j) := by
  have m : D.rev.IsHit (fun a b => C.H (L.e a) (L.e b)) := by
    refine ⟨fun a => C.hit_system.diag _, ?_⟩
    intro a b ne
    have h := C.hit_system.step _ _ (L.e.injective.ne ne)
    unfold Coal.Rev.L at *
    rw [← L.e.sum_comp] at h
    simpa only [L.rate] using h
  have hh : D.rev.IsHit (SecondReading.H D) := (lift D).hit_system
  exact congrFun (congrFun (hh.unique m D.irreducible) i) j

include L

theorem h : SecondReading.h D = C.h := by
  unfold SecondReading.h Chain.h
  simp_rw [L.hitting]
  exact L.pair (f := C.H)

theorem M : SecondReading.M D = C.M := by
  unfold Chain.M
  rw [← L.e.iSup_comp]
  change (⨆ y, SecondReading.stationaryH D y) = _
  refine iSup_congr fun y => ?_
  unfold SecondReading.stationaryH Chain.Hpi Coal.Rev.E
  rw [← L.e.sum_comp (fun x => C.R.pi x * C.H x (L.e y))]
  simp only [L.mass, L.hitting, Chain.pi]

theorem T : SecondReading.T D = C.T := by
  change (lift D).T = _
  rw [commute_real, commute_real, ← L.e.iSup_comp (g := fun x => ⨆ y, C.H x y + C.H y x)]
  change (⨆ x, ⨆ y, SecondReading.H D x y + SecondReading.H D y x) = _
  refine iSup_congr fun i => ?_
  rw [← L.e.iSup_comp (g := fun y => C.H (L.e i) y + C.H y (L.e i))]
  simp_rw [L.hitting]

theorem tau : SecondReading.tau0 D = C.tau := by
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) D.card_ge_two⟩
  change (lift D).tau = _
  rw [kemeny_real _ i, kemeny_real _ (L.e i), ← L.e.sum_comp
    (fun y => C.pi y * C.H (L.e i) y)]
  change ∑ y, D.rev.pi y * SecondReading.H D i y = _
  simp_rw [L.mass, L.hitting]
end Labels
end Mixing.Bridge
