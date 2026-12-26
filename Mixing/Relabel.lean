module

public import Mixing.Corollary
public import Mixing.SecondReading

@[expose] public section

noncomputable section
open Finset Matrix
namespace Mixing.Bridge

def lift {n : ℕ} (D : SecondReading.Chain n) : Chain where
  V := Fin n
  size := by simpa using D.card_ge_two
  R := D.rev
  irr := D.irreducible

theorem size {n : ℕ} (D : SecondReading.Chain n) : (lift D).n = n :=
  Fintype.card_fin n

structure Labels (C : Chain) {n : ℕ} (D : SecondReading.Chain n) where
  e : Fin n ≃ C.V
  mass : ∀ i, D.rev.pi i = C.pi (e i)
  rate : ∀ i j, D.rev.q i j = C.R.q (e i) (e j)

def identity {n : ℕ} (D : SecondReading.Chain n) : Labels (lift D) D :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

theorem rename (C : Chain) {n : ℕ} (card : C.n = n) :
    ∃ D : SecondReading.Chain n, Nonempty (Labels C D) := by
  let e : Fin n ≃ C.V := Fintype.equivOfCardEq ((Fintype.card_fin n).trans card.symm)
  let R : Coal.Rev (Fin n) := {
    pi := fun i => C.pi (e i)
    q := fun i j => C.R.q (e i) (e j)
    pi_pos := fun _ => C.R.pi_pos _
    pi_sum := (e.sum_comp C.pi).trans C.R.pi_sum
    q_nonneg := fun _ _ => C.R.q_nonneg _ _
    rev := fun _ _ => C.R.rev _ _
  }
  have irr : R.Irreducible := by
    intro i j
    have m : ∀ a b, 0 < C.R.q a b → 0 < R.q (e.symm a) (e.symm b) := by
      intro a b h
      simpa [R] using h
    have l := Relation.ReflTransGen.lift (r := fun a b => 0 < C.R.q a b)
      (p := fun a b => 0 < R.q a b) e.symm m (e i) (e j) (C.irr _ _)
    change Relation.ReflTransGen _ (e.symm (e i)) (e.symm (e j)) at l
    simpa using l
  exact ⟨⟨card ▸ C.size, R, irr⟩, ⟨⟨e, fun _ => rfl, fun _ _ => rfl⟩⟩⟩

theorem prod_max {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ι → ℝ) :
    SecondReading.maxRange (fun xy : ι × ι => f xy.1 xy.2) = ⨆ i, ⨆ j, f i j := by
  let g := fun xy : ι × ι => f xy.1 xy.2
  change (⨆ u, g u) = _
  apply le_antisymm
  · refine ciSup_le fun ⟨i,j⟩ => ?_
    exact (le_ciSup (Set.finite_range (f i)).bddAbove j).trans
      (le_ciSup (Set.finite_range (fun i => ⨆ j, f i j)).bddAbove i)
  · exact ciSup_le fun i => ciSup_le fun j => le_ciSup (Set.finite_range g).bddAbove (i,j)

namespace Labels
variable {C : Chain} {n : ℕ} {D : SecondReading.Chain n} (L : Labels C D)

open scoped Matrix.Norms.Operator in
theorem transition (t : ℝ) (i j : Fin n) :
    SecondReading.transition D t i j = C.P t (L.e i) (L.e j) := by
  let F := reindexAlgEquiv ℝ ℝ L.e.symm
  have cont : Continuous F := F.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hq : F C.Q = SecondReading.generator D := by
    ext a b
    change C.Q (L.e a) (L.e b) = _
    simp only [Chain.Q, of_apply, SecondReading.generator, L.rate, L.e.injective.eq_iff,
      L.e.sum_comp]
  have h := NormedSpace.map_exp F cont (t • C.Q)
  rw [map_smul, hq] at h
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h.symm

theorem tv {μ ν : C.V → ℝ} :
    SecondReading.tv (fun i => μ (L.e i)) (fun i => ν (L.e i)) = C.tv μ ν := by
  unfold Chain.tv
  rw [← L.e.finsetCongr.iSup_comp]
  change (⨆ A : Finset (Fin n), |∑ i ∈ A, (μ (L.e i) - ν (L.e i))|) = _
  refine iSup_congr fun A => ?_
  change _ = |∑ z ∈ A.map L.e.toEmbedding, μ z - ∑ z ∈ A.map L.e.toEmbedding, ν z|
  rw [sum_map, sum_map, sum_sub_distrib]
  rfl

include L

theorem d : SecondReading.d D = C.d := by
  funext t
  unfold Chain.d
  rw [← L.e.iSup_comp]
  change (⨆ i, SecondReading.tv (SecondReading.transition D t i) D.rev.pi) = _
  refine iSup_congr fun i => ?_
  rw [show SecondReading.transition D t i = fun j => C.P t (L.e i) (L.e j) from
        funext (L.transition t i), show D.rev.pi = fun j => C.pi (L.e j) from funext L.mass]
  exact L.tv

theorem pair {f : C.V → C.V → ℝ} :
    SecondReading.maxRange (fun xy : Fin n × Fin n => f (L.e xy.1) (L.e xy.2)) =
      ⨆ i, ⨆ j, f i j := by
  let : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) D.card_ge_two⟩⟩
  rw [prod_max (fun i j => f (L.e i) (L.e j))]
  simp_rw [L.e.iSup_comp]
  exact L.e.iSup_comp (g := fun a => ⨆ b, f a b)

theorem dbar : SecondReading.dbar D = C.dbar := by
  funext t
  unfold SecondReading.dbar Chain.dbar
  rw [← L.pair]
  refine congrArg SecondReading.maxRange (funext fun a => ?_)
  simp only [show ∀ i, SecondReading.transition D t i = fun j => C.P t (L.e i) (L.e j)
    from fun i => funext (L.transition t i)]
  exact L.tv

theorem sep : SecondReading.separation D = C.sep := by
  funext t
  unfold SecondReading.separation Chain.sep
  simp_rw [L.transition, L.mass]
  exact L.pair (f := fun x y => 1 - C.P t x y / C.pi y)

theorem uniform : SecondReading.uniformDistance D = C.u := by
  funext t
  unfold SecondReading.uniformDistance Chain.u
  simp_rw [L.transition, L.mass]
  exact L.pair (f := fun x y => |C.P t x y / C.pi y - 1|)
end Labels
end Mixing.Bridge
