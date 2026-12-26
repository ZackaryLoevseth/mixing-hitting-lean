module

public import Mixing.Kemeny

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Mixing

theorem exp_prob : IsProbabilityMeasure exponentials := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold exponentials
  infer_instance

def sumCDF (k : ℕ) (t : ℝ) := exponentials.real {ω | GammaSum k ω ≤ t}

theorem sumCDF_succ (k : ℕ) (t : ℝ) :
    sumCDF (k+1) t = ∫ x, (exponentialPDF 1 x).toReal * sumCDF k (t-x) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure exponentials := exp_prob
  let X := fun i : ℕ => fun ω : ℕ → ℝ => ω i
  have ind : iIndepFun X exponentials := iIndepFun_infinitePi
    (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id) (fun _ => measurable_id)
  have cut : IndepFun (X k) (GammaSum k) exponentials := by
    have h := ind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i)
      (s := range k) (i := k) (by simp)
    rw [show (∑ j ∈ range k, X j) = GammaSum k by funext ω; simp [X,GammaSum]] at h
    exact h.symm
  have mx : Measurable (X k) := measurable_pi_apply _
  have mg : Measurable (GammaSum k) := by unfold GammaSum; fun_prop
  let ν := Measure.map (GammaSum k) exponentials
  let A := {z : ℝ × ℝ | z.2 ≤ t-z.1}
  have ma : MeasurableSet A := measurableSet_le measurable_snd (by fun_prop)
  have joint : Measure.map (fun ω => (X k ω, GammaSum k ω)) exponentials =
      (expMeasure 1).prod ν := by
    rw [cut.map_prod_eq_prod_map_map mx.aemeasurable mg.aemeasurable]
    have eval : Measure.map (X k) exponentials = expMeasure 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) k
    rw [eval]
  have event : {ω | GammaSum (k+1) ω ≤ t} =
      (fun ω => (X k ω, GammaSum k ω)) ⁻¹' A := by
    ext ω
    simp [X,A,GammaSum,sum_range_succ,le_sub_iff_add_le]
  have sect (x : ℝ) : ν (Prod.mk x ⁻¹' A) = exponentials {ω | GammaSum k ω ≤ t-x} := by
    rw [show Prod.mk x ⁻¹' A = Set.Iic (t-x) from rfl]
    exact Measure.map_apply mg measurableSet_Iic
  unfold sumCDF Measure.real
  rw [event, ← Measure.map_apply (mx.prodMk mg) ma, joint, Measure.prod_apply ma,
    ← integral_toReal (measurable_measure_prodMk_left ma).aemeasurable
      (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))]
  simp_rw [sect]
  have hd : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  exact integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _

theorem sumCDF_negative (k : ℕ) (t : ℝ) (ht : t < 0) : sumCDF k t = 0 := by
  induction k generalizing t with
  | zero => simp [sumCDF,GammaSum, not_le.mpr ht]
  | succ k ih =>
    rw [sumCDF_succ]
    refine Eq.trans ?_ (integral_zero ℝ ℝ (μ := volume))
    apply congrArg (fun f : ℝ → ℝ => ∫ x, f x)
    funext x
    rcases lt_or_ge x 0 with h|h
    · simp [exponentialPDF_of_neg h]
    · rw [ih _ (by linarith), mul_zero]

theorem sumCDF_integral (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    sumCDF (k+1) t = ∫ x in (0:ℝ)..t, Real.exp (-x) * sumCDF k (t-x) := by
  rw [sumCDF_succ, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply congrArg (fun f : ℝ → ℝ => ∫ x, f x)
  funext x
  by_cases h : x ∈ Set.Icc 0 t
  · rw [Set.indicator_of_mem h, exponentialPDF_of_nonneg h.1]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [Set.indicator_of_notMem h]
    rcases lt_or_ge x 0 with hn|hn
    · simp [exponentialPDF_of_neg hn]
    · rw [sumCDF_negative _ _ (by linarith [not_le.mp (fun hx => h ⟨hn,hx⟩ : ¬ x ≤ t)]), mul_zero]
end Mixing
