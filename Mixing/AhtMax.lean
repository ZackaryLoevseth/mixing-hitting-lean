module

public import Mixing.AhtLaw

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Mixing.AHT

variable {s : Finset ℕ} {i : ℕ} {a : ℕ → ℝ}

theorem atom (hi : i ∈ s) (hp : 0 < a i) (t : ℝ) :
    exponentials {ω | total s a ω = t} = 0 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure exponentials := exp_prob
  let r := s.erase i
  have hn : i ∉ r := notMem_erase _ _
  let A := {z : ℝ × ℝ | a i * z.1 + z.2 = t}
  have ma : MeasurableSet A := measurableSet_eq_fun (by fun_prop) measurable_const
  have mg : Measurable (total r a) := by unfold total; fun_prop
  have ev : {ω | total s a ω = t} =
      (fun ω : ℕ → ℝ => (ω i, total r a ω)) ⁻¹' A := by
    ext ω
    exact Iff.of_eq (congrArg (· = t) (add_sum_erase s (fun j => a j * ω j) hi).symm)
  rw [ev, ← Measure.map_apply ((measurable_pi_apply i).prodMk mg) ma, joint a hn,
    Measure.prod_apply_symm ma]
  have zero (y : ℝ) : expMeasure 1 ((fun x => (x,y)) ⁻¹' A) = 0 := by
    have e : (fun x => (x,y)) ⁻¹' A = {(t-y)/a i} := by
      ext x
      change a i * x + y = t ↔ x = (t-y)/a i
      rw [eq_div_iff hp.ne', mul_comm x, eq_sub_iff_add_eq]
    rw [e]
    exact withDensity_absolutelyContinuous volume (gammaPDF 1 1) (measure_singleton _)
  simp_rw [zero]
  simp

theorem continuous_F (hi : i ∈ s) (hp : 0 < a i) (t : ℝ) :
    ContinuousAt (fun b => F s b t) a := by
  let : IsProbabilityMeasure exponentials := exp_prob
  let A := fun b => {ω | total s b ω ≤ t}
  have ma (b : ℕ → ℝ) : MeasurableSet (A b) := measurableSet_le
    (by unfold total; fun_prop) measurable_const
  have e : ∀ᵐ ω ∂exponentials, total s a ω ≠ t := by
    rw [ae_iff]
    simpa using atom hi hp t
  have lim : Tendsto (fun b => exponentials (A b)) (𝓝 a) (𝓝 (exponentials (A a))) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (ma a) ma
    filter_upwards [e] with ω hω
    have h : ContinuousAt (fun b => total s b ω) a := by apply Continuous.continuousAt; unfold total; fun_prop
    rcases hω.lt_or_gt with h₁|h₁
    · filter_upwards [h.eventually (gt_mem_nhds h₁)] with b hb
      exact iff_of_true (le_of_lt hb) h₁.le
    · filter_upwards [h.eventually (lt_mem_nhds h₁)] with b hb
      exact iff_of_false (not_le.mpr hb) (not_le.mpr h₁)
  exact (ENNReal.tendsto_toReal (measure_ne_top exponentials _)).comp lim

def simplex (s : Finset ℕ) := {a : ℕ → ℝ | (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ ∑ i ∈ s, a i = 1}

theorem attains (t : ℝ) (hne : (simplex s).Nonempty) :
    ∃ b ∈ simplex s, ∀ a ∈ simplex s, F s b t ≤ F s a t := by
  have hc : IsCompact (simplex s) := by
    have h : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (0:ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hs : IsClosed {a : ℕ → ℝ | ∑ i ∈ s, a i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    simpa [simplex,Set.pi,Set.ofPred_and] using h.inter_right hs
  refine hc.exists_isMinOn hne (f := fun a => F s a t) ?_
  intro a ha
  obtain ⟨i,hi,hp⟩ : ∃ i ∈ s, 0 < a i := by
    by_contra! hn
    have q := sum_nonpos hn
    rw [ha.2] at q
    exact one_pos.not_ge q
  exact (continuous_F hi hp t).continuousWithinAt
end Mixing.AHT

