module

public import Mixing.JumpAverage
public import Mixing.Relabel

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace Mixing

/-- The matrix exponential and the law used for the hitting times are tied to the same walk. -/
def Semigroup_process_law : Prop :=
  ∀ (C : Chain) (t : ℝ), 0 ≤ t → ∀ x y : C.V, C.P t x y =
    (Coal.ctmc (Coal.walkRate C.R) x
      {ω | Coal.StateAt (Coal.walkRate C.R) ω (ENNReal.ofReal t) y}).toReal

namespace Chain
variable (C : Chain)

theorem error_vanish (x y : C.V) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (C.errorMass x y t) atTop (𝓝 0) := by
  have h := C.ratio_bounds ht
  have tt := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one h.1 h.2)
  rw [ENNReal.ofReal_zero] at tt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tt (fun _ => zero_le) ?_
  intro n
  calc
    _ ≤ ∫⁻ _α, ENNReal.ofReal (C.ratio t ^ n) ∂C.states x :=
      lintegral_mono fun α => ENNReal.ofReal_le_ofReal
        (C.fold_bounds α (α n) y n ht t ⟨ht,le_rfl⟩).2
    _ = _ := by simp

theorem partial_visits (x y : C.V) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (∑ n ∈ range N, Coal.ctmc (Coal.walkRate C.R) x (C.visit n y t)) + C.errorMass x y t N =
      ENNReal.ofReal (C.P t x y) := by
  induction N with
  | zero =>
    rw [sum_range_zero,zero_add]
    exact Coal.lintegral_chain_zero (κ := Coal.jump (Coal.walkRate C.R)) (s₀ := x)
      (fun z => ENNReal.ofReal (C.P t z y))
  | succ N ih =>
    rw [sum_range_succ,add_assoc,← C.error_step x y t ht N,ih]

theorem process_probability (x y : C.V) (t : ℝ) (ht : 0 ≤ t) :
    Coal.ctmc (Coal.walkRate C.R) x
      {ω | Coal.StateAt (Coal.walkRate C.R) ω (ENNReal.ofReal t) y} = ENNReal.ofReal (C.P t x y) := by
  obtain ⟨evt,dis⟩ := C.visits y t
  rw [evt,measure_iUnion dis (fun n => C.measurable_visit n y t)]
  have h := (ENNReal.tendsto_nat_tsum (fun n => Coal.ctmc (Coal.walkRate C.R) x
    (C.visit n y t))).add (C.error_vanish x y t ht)
  rw [add_zero] at h
  simp_rw [C.partial_visits x y t ht] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Chain

theorem semigroup_process_law : Semigroup_process_law := by
  intro C t ht x y
  rw [C.process_probability x y t ht,ENNReal.toReal_ofReal (C.P_nonnegative ht x y)]

theorem semigroup_process_second : SecondReading.Semigroup_process_law := by
  intro n D t ht x y
  exact semigroup_process_law (Bridge.lift D) t ht x y

end Mixing
