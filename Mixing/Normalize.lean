module

public import Mixing.AhtMax

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.Chain
variable (C : Chain)

def alpha (i : ℕ) := if i < C.n-1 then 1 / C.ascRate i / C.tau else 0

theorem alpha_ok : C.alpha ∈ AHT.simplex (range (C.n-1)) := by
  have pos (i : ℕ) : 0 ≤ C.alpha i := by
    unfold alpha
    split
    · exact (div_pos (one_div_pos.mpr (C.asc_pos _)) C.tau_pos).le
    · exact le_rfl
  have sum : ∑ i ∈ range (C.n-1), C.alpha i = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [alpha,share] using C.share_sum
  refine ⟨fun i => ⟨pos i,?_⟩,sum⟩
  by_cases h : i < C.n-1
  · exact (single_le_sum (fun j _ => pos j) (mem_range.mpr h)).trans_eq sum
  · simp [alpha,h]

theorem normalized_tail (t : ℝ) :
    spectralTail C t = 1 - AHT.F (range (C.n-1)) C.alpha (t / C.tau) := by
  let m := C.n-1
  let μ := SecondReading.independentExponentials m
  let B := {z : Fin m → ℝ | (∑ i, z i / C.ascRate i.val) ≤ t}
  have mb : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have ev : weightedCDF C.ascRate m t = μ.real B := by
    unfold weightedCDF Measure.real μ
    rw [← Bridge.marginal (fun i : Fin m => i.val+1)
      (fun i j h => Fin.ext (Nat.add_right_cancel h)), Measure.map_apply (by fun_prop) mb]
    simp only [B,Set.preimage_ofPred_eq,weightedSum,← Fin.sum_univ_eq_sum_range]
  rw [C.tail_eq,ev]
  unfold AHT.F Measure.real μ
  rw [← Bridge.marginal (fun i : Fin m => i.val) Fin.val_injective,
    Measure.map_apply (by fun_prop) mb]
  congr 3
  ext ω
  change (∑ i : Fin m, ω i.val / C.ascRate i.val) ≤ t ↔
    AHT.total (range m) C.alpha ω ≤ t/C.tau
  unfold AHT.total
  rw [← Fin.sum_univ_eq_sum_range, le_div_iff₀ C.tau_pos, sum_mul]
  have h (i : Fin m) : C.alpha i.val * ω i.val * C.tau = ω i.val / C.ascRate i.val := by
    rw [alpha,ite_eq_left i.isLt]
    field_simp [C.tau_pos.ne', (C.asc_pos _).ne']
  simp_rw [h]

theorem spectral_zero : spectralTail C 0 ≤ bestS C.n (0/C.tau) := by
  let : IsProbabilityMeasure exponentials := exp_prob
  have hn : 2 ≤ C.n := C.size
  let i : Fin (C.n-1) := ⟨0,by omega⟩
  have h := le_ciSup (f := fun j : Fin (C.n-1) => S (j.val+1) (0/C.tau))
    (Set.finite_range _).bddAbove i
  refine le_trans ?_ h
  change spectralTail C 0 ≤ S 1 (0/C.tau)
  rw [zero_div, erlang_formula 1 le_rfl 0 le_rfl]
  simp only [mul_zero,neg_zero,Real.exp_zero,sum_range_one,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,mul_one]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
end Mixing.Chain

