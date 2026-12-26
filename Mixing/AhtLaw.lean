module

public import Mixing.TraceSum

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
namespace Mixing.AHT

def total (s : Finset ℕ) (a : ℕ → ℝ) (ω : ℕ → ℝ) := ∑ i ∈ s, a i * ω i
def F (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  exponentials.real {ω | total s a ω ≤ t}

variable {s : Finset ℕ} {i : ℕ} (a : ℕ → ℝ)

theorem same {b : ℕ → ℝ} (he : ∀ j ∈ s, a j = b j) : F s a = F s b := by
  have e : total s a = total s b := by
    funext ω
    exact sum_congr rfl fun j hj => by rw [he j hj]
  funext x
  unfold F
  rw [e]

theorem cut (hi : i ∉ s) : IndepFun (fun ω : ℕ → ℝ => ω i) (total s a) exponentials := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let X := fun j : ℕ => fun ω : ℕ → ℝ => ω j
  have ind : iIndepFun X exponentials := iIndepFun_infinitePi
    (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id) (fun _ => measurable_id)
  let Y := fun j : ℕ => fun x : ℝ => if j = i then x else a j * x
  have my (j : ℕ) : Measurable (Y j) := by unfold Y; split_ifs <;> fun_prop
  have h := (ind.comp Y my).indepFun_finsetSum_of_notMem
    (fun j => (my j).comp (measurable_pi_apply _)) hi
  have eq : (∑ j ∈ s, Y j ∘ X j) = total s a := by
    funext ω
    simp only [Finset.sum_apply]
    exact sum_congr rfl fun j hj => by simp [Y,X,show j ≠ i by rintro rfl; contradiction]
  rw [eq,show Y i ∘ X i = X i by funext ω; simp [Y]] at h
  exact h.symm

theorem joint (hi : i ∉ s) :
    Measure.map (fun ω : ℕ → ℝ => (ω i, total s a ω)) exponentials =
      (expMeasure 1).prod (Measure.map (total s a) exponentials) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure exponentials := exp_prob
  have m : Measurable (total s a) := by unfold total; fun_prop
  rw [(cut a hi).map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable m.aemeasurable]
  have eval : Measure.map (fun ω : ℕ → ℝ => ω i) exponentials = expMeasure 1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) i
  rw [eval]

theorem F_insert (hi : i ∉ s) (t : ℝ) :
    F (insert i s) a t = ∫ x, (exponentialPDF 1 x).toReal * F s a (t-a i*x) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure exponentials := exp_prob
  have mg : Measurable (total s a) := by unfold total; fun_prop
  let ν := Measure.map (total s a) exponentials
  let A := {z : ℝ × ℝ | z.2 ≤ t-a i*z.1}
  have ma : MeasurableSet A := measurableSet_le measurable_snd (by fun_prop)
  have event : {ω | total (insert i s) a ω ≤ t} =
      (fun ω : ℕ → ℝ => (ω i, total s a ω)) ⁻¹' A := by
    ext ω
    simp [A,total,sum_insert hi,le_sub_iff_add_le',add_comm]
  have sect (x : ℝ) : ν (Prod.mk x ⁻¹' A) = exponentials {ω | total s a ω ≤ t-a i*x} := by
    rw [show Prod.mk x ⁻¹' A = Set.Iic (t-a i*x) from rfl]
    exact Measure.map_apply mg measurableSet_Iic
  unfold F Measure.real
  rw [event, ← Measure.map_apply ((measurable_pi_apply i).prodMk mg) ma, joint a hi, Measure.prod_apply ma,
    ← integral_toReal (measurable_measure_prodMk_left ma).aemeasurable
      (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))]
  unfold ν at sect
  simp_rw [sect]
  have hd : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  exact integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _

theorem F_negative (ha : ∀ i ∈ s, 0 ≤ a i) (t : ℝ) (ht : t < 0) : F s a t = 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp [F,total,not_le.mpr ht]
  | @insert i s hi ih =>
    rw [F_insert a hi]
    refine Eq.trans ?_ (integral_zero ℝ ℝ (μ := volume))
    apply congrArg (fun f : ℝ → ℝ => ∫ x, f x)
    funext x
    rcases lt_or_ge x 0 with h|h
    · simp [exponentialPDF_of_neg h]
    · rw [ih (fun j hj => ha j (mem_insert_of_mem hj)) _
        (by linarith [mul_nonneg (ha i (mem_insert_self i s)) h]), mul_zero]

theorem F_conv (hi : i ∉ s) (ha : ∀ j ∈ s, 0 ≤ a j) (hp : 0 < a i) {t : ℝ} (ht : 0 ≤ t) :
    F (insert i s) a t = ∫ x in (0:ℝ)..(t/a i), Real.exp (-x) * F s a (t-a i*x) := by
  rw [F_insert a hi, intervalIntegral.integral_of_le (div_nonneg ht hp.le),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply congrArg (fun f : ℝ → ℝ => ∫ x, f x)
  funext x
  by_cases h : x ∈ Set.Icc 0 (t/a i)
  · rw [Set.indicator_of_mem h, exponentialPDF_of_nonneg h.1]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [Set.indicator_of_notMem h]
    rcases lt_or_ge x 0 with hn|hn
    · simp [exponentialPDF_of_neg hn]
    · have hx : t/a i < x := not_le.mp fun le => h ⟨hn,le⟩
      rw [F_negative a ha _ (sub_neg.mpr ((div_lt_iff₀' hp).mp hx)), mul_zero]
end Mixing.AHT

