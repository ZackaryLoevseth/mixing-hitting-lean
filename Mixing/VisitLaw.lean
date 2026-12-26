module

public import Mixing.WaitBound

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Mixing.Chain
open AHT
variable (C : Chain)

abbrev states (x : C.V) := Coal.chain (Coal.jump (Coal.walkRate C.R)) x
abbrev paths := (ℕ → C.V) × (ℕ → ℝ)

def reached (n : ℕ) (t : ℝ) : Set C.paths :=
  {ω | Coal.enter (Coal.walkRate C.R) ω n ≤ ENNReal.ofReal t}

def visit (n : ℕ) (y : C.V) (t : ℝ) : Set C.paths :=
  (C.reached n t \ C.reached (n+1) t) ∩ {ω | ω.1 n = y}

theorem measurable_reached (n : ℕ) (t : ℝ) : MeasurableSet (C.reached n t) := by
  have hw (k : ℕ) : Measurable fun ω : C.paths => Coal.wait (Coal.walkRate C.R) ω k :=
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_snd)).div
      ((measurable_of_countable fun s => Coal.walkRate C.R s Set.univ).comp
        ((measurable_pi_apply k).comp measurable_fst))
  exact measurableSet_le (Finset.measurable_fun_sum _ (fun k _ => hw k)) measurable_const

theorem measurable_visit (n : ℕ) (y : C.V) (t : ℝ) : MeasurableSet (C.visit n y t) :=
  ((C.measurable_reached n t).diff (C.measurable_reached (n+1) t)).inter
    ((measurableSet_singleton y).preimage (show Measurable (fun ω : C.paths => ω.1 n) by fun_prop))

theorem nested_reached (t : ℝ) : Antitone (fun n => C.reached n t) := by
  intro m n h ω hn
  have e : Coal.enter (Coal.walkRate C.R) ω m ≤ Coal.enter (Coal.walkRate C.R) ω n :=
    Finset.sum_le_sum_of_subset (range_mono h)
  exact e.trans hn

theorem visits (y : C.V) (t : ℝ) :
    {ω | Coal.StateAt (Coal.walkRate C.R) ω (ENNReal.ofReal t) y} = ⋃ n, C.visit n y t ∧
    Pairwise (Function.onFun Disjoint (fun n => C.visit n y t)) := by
  constructor
  · ext ω
    simp only [Set.mem_ofPred_eq,Coal.StateAt,Set.mem_iUnion,visit,Set.mem_inter_iff,
      Set.mem_sdiff,reached,not_le,and_assoc]
  · have h {m n : ℕ} (l : m < n) : Disjoint (C.visit m y t) (C.visit n y t) :=
      Set.disjoint_left.mpr fun _ hm hn => hm.1.2 (C.nested_reached t l hn.1.1)
    exact fun _ _ ne => (lt_or_gt_of_ne ne).elim h (fun u => (h u).symm)

theorem reached_law (α : ℕ → C.V) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    exponentials.real (Prod.mk α ⁻¹' C.reached n t) = C.foldWait α n (fun _ => 1) t := by
  have pos : ∀ᵐ e ∂exponentials, ∀ k, 0 < e k := by
    rw [ae_all_iff]
    intro k
    have h := Coal.exp_pos_ae
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) k] at h
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h
  rw [← C.fold_cdf α n t ht]
  apply measureReal_congr
  filter_upwards [pos] with e he
  change Coal.enter (Coal.walkRate C.R) (α,e) n ≤ ENNReal.ofReal t ↔
    total (range n) (fun i => C.spanAt (α i)) e ≤ t
  rw [← ENNReal.ofReal_le_ofReal_iff ht]
  unfold total Coal.enter
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (C.span_pos _).le (he i).le)]
  apply iff_of_eq
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Coal.walkRate_univ,spanAt,← div_eq_inv_mul,
    ENNReal.ofReal_div_of_pos (C.total_pos _)]

theorem visit_law (α : ℕ → C.V) (n : ℕ) (y : C.V) (t : ℝ) (ht : 0 ≤ t) :
    exponentials.real (Prod.mk α ⁻¹' C.visit n y t) = C.occupied α n y t := by
  let : IsProbabilityMeasure exponentials := exp_prob
  by_cases h : α n = y
  · have eq : Prod.mk α ⁻¹' C.visit n y t =
        (Prod.mk α ⁻¹' C.reached n t) \ (Prod.mk α ⁻¹' C.reached (n+1) t) := by
      ext e; simp [visit,h]
    have me : Measurable (Prod.mk α : (ℕ → ℝ) → C.paths) := by fun_prop
    have sub : Prod.mk α ⁻¹' C.reached (n+1) t ⊆ Prod.mk α ⁻¹' C.reached n t :=
      Set.preimage_mono (C.nested_reached t (Nat.le_succ n))
    rw [eq,measureReal_sdiff (μ := exponentials) sub ((C.measurable_reached _ t).preimage me)
      (measure_ne_top _ _),
      C.reached_law _ _ _ ht,C.reached_law _ _ _ ht,occupied,ite_eq_left h,mul_one]
  · have eq : Prod.mk α ⁻¹' C.visit n y t = ∅ := by ext e; simp [visit,h]
    simp [eq,occupied,h]

theorem visit_probability (x y : C.V) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Coal.ctmc (Coal.walkRate C.R) x (C.visit n y t) =
      ∫⁻ α, ENNReal.ofReal (C.occupied α n y t) ∂C.states x := by
  let : IsProbabilityMeasure exponentials := exp_prob
  change ((C.states x).prod exponentials) _ = _
  rw [Measure.prod_apply (C.measurable_visit _ _ _)]
  exact lintegral_congr fun α => by
    rw [← C.visit_law α n y t ht,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Mixing.Chain
