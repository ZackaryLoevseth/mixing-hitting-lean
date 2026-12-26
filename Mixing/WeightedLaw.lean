module

public import Mixing.Prefixes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Mixing

def weightedSum (r : ℕ → ℝ) (k : ℕ) (ω : ℕ → ℝ) := ∑ i ∈ range k, ω (i+1)/r i
def weightedCDF (r : ℕ → ℝ) (k : ℕ) (t : ℝ) := exponentials.real {ω | weightedSum r k ω ≤ t}

variable (r : ℕ → ℝ)
theorem weightedCDF_succ (k : ℕ) (t : ℝ) :
    weightedCDF r (k+1) t = ∫ x, (exponentialPDF 1 x).toReal * weightedCDF r k (t-x/r k) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure exponentials := exp_prob
  let X := fun i : ℕ => fun ω : ℕ → ℝ => ω (i+1)
  have all : iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) exponentials := iIndepFun_infinitePi
    (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id) (fun _ => measurable_id)
  have ind : iIndepFun X exponentials :=
    all.precomp (g := fun i => i+1) (fun _ _ h => Nat.add_right_cancel h)
  let Y := fun i : ℕ => fun x : ℝ => if i = k then x else x/r i
  have my (i : ℕ) : Measurable (Y i) := by unfold Y; split_ifs <;> fun_prop
  have cut : IndepFun (X k) (weightedSum r k) exponentials := by
    have h := (ind.comp Y my).indepFun_finsetSum_of_notMem
      (fun i => (my i).comp (measurable_pi_apply _)) (s := range k) (i := k) (by simp)
    have sum : (∑ j ∈ range k, Y j ∘ X j) = weightedSum r k := by
      funext ω
      simp only [Finset.sum_apply]
      exact sum_congr rfl fun j hj => by simp [Y,X,ne_of_lt (mem_range.mp hj)]
    rw [sum,show Y k ∘ X k = X k by funext ω; simp [Y]] at h
    exact h.symm
  have mx : Measurable (X k) := measurable_pi_apply _
  have mg : Measurable (weightedSum r k) := by unfold weightedSum; fun_prop
  let ν := Measure.map (weightedSum r k) exponentials
  let A := {z : ℝ × ℝ | z.2 ≤ t-z.1/r k}
  have ma : MeasurableSet A := measurableSet_le measurable_snd (by fun_prop)
  have joint : Measure.map (fun ω => (X k ω, weightedSum r k ω)) exponentials =
      (expMeasure 1).prod ν := by
    rw [cut.map_prod_eq_prod_map_map mx.aemeasurable mg.aemeasurable]
    have eval : Measure.map (X k) exponentials = expMeasure 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) (k+1)
    rw [eval]
  have event : {ω | weightedSum r (k+1) ω ≤ t} =
      (fun ω => (X k ω, weightedSum r k ω)) ⁻¹' A := by
    ext ω
    simp [X,A,weightedSum,sum_range_succ,le_sub_iff_add_le]
  have sect (x : ℝ) : ν (Prod.mk x ⁻¹' A) = exponentials {ω | weightedSum r k ω ≤ t-x/r k} := by
    rw [show Prod.mk x ⁻¹' A = Set.Iic (t-x/r k) from rfl]
    exact Measure.map_apply mg measurableSet_Iic
  unfold weightedCDF Measure.real
  rw [event, ← Measure.map_apply (mx.prodMk mg) ma, joint, Measure.prod_apply ma,
    ← integral_toReal (measurable_measure_prodMk_left ma).aemeasurable
      (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))]
  simp_rw [sect]
  have hd : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  exact integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _

theorem weightedCDF_negative (hr : ∀ i, 0 < r i) (k : ℕ) (t : ℝ) (ht : t < 0) : weightedCDF r k t = 0 := by
  induction k generalizing t with
  | zero => simp [weightedCDF,weightedSum, not_le.mpr ht]
  | succ k ih =>
    rw [weightedCDF_succ]
    refine Eq.trans ?_ (integral_zero ℝ ℝ (μ := volume))
    apply congrArg (fun f : ℝ → ℝ => ∫ x, f x)
    funext x
    rcases lt_or_ge x 0 with h|h
    · simp [exponentialPDF_of_neg h]
    · rw [ih _ (by linarith [div_nonneg h (hr k).le]), mul_zero]

theorem weightedCDF_integral (hr : ∀ i, 0 < r i) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    weightedCDF r (k+1) t = ∫ x in (0:ℝ)..(t*r k), Real.exp (-x) * weightedCDF r k (t-x/r k) := by
  rw [weightedCDF_succ, intervalIntegral.integral_of_le (mul_nonneg ht (hr k).le), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply congrArg (fun f : ℝ → ℝ => ∫ x, f x)
  funext x
  by_cases h : x ∈ Set.Icc 0 (t*r k)
  · rw [Set.indicator_of_mem h, exponentialPDF_of_nonneg h.1]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [Set.indicator_of_notMem h]
    rcases lt_or_ge x 0 with hn|hn
    · simp [exponentialPDF_of_neg hn]
    · have hx : t*r k < x := not_le.mp fun le => h ⟨hn,le⟩
      rw [weightedCDF_negative r hr _ _ (sub_neg.mpr ((lt_div_iff₀ (hr k)).mpr hx)), mul_zero]
end Mixing

namespace Mixing
theorem weightedCDF_integrable (r : ℕ → ℝ) (k : ℕ) (t μ : ℝ) (hμ : 0 < μ) :
    IntervalIntegrable (fun x => Real.exp (-x) * weightedCDF r k (t-x/μ)) volume 0 (t*μ) := by
  let : IsProbabilityMeasure exponentials := exp_prob
  have mono : Monotone (weightedCDF r k) := by
    intro a b le
    exact measureReal_mono (fun ω hw => le_trans hw le)
  have anti : Antitone (fun x => weightedCDF r k (t-x/μ)) :=
    fun _ _ le => mono (sub_le_sub_left (div_le_div_of_nonneg_right le hμ.le) _)
  exact anti.intervalIntegrable.continuousOn_mul (g := fun x => Real.exp (-x)) (by fun_prop)
end Mixing
