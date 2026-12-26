module

public import Mixing.VisitLaw

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Mixing.Chain
open AHT
variable (C : Chain)

theorem jump_single (x z : C.V) :
    (∫⁻ w, (if w=z then 1 else 0 : ℝ≥0∞) ∂Coal.jump (Coal.walkRate C.R) x) =
    ENNReal.ofReal (C.jumpP x z) := by
  have hp := C.total_pos x
  have hn : Coal.walkRate C.R x Set.univ ≠ 0 := by
    rw [Coal.walkRate_univ]; exact (ENNReal.ofReal_pos.mpr hp).ne'
  rw [Coal.lintegral_jump hn,Coal.lintegral_walkRate,Coal.walkRate_univ,
    jumpP,ENNReal.ofReal_mul (C.span_pos _).le,spanAt,ENNReal.ofReal_inv_of_pos hp]
  simp [mul_ite]

theorem average_next (x : C.V) (n : ℕ) (G : (ℕ → C.V) → C.V → ℝ≥0∞)
    (locality : ∀ α β : ℕ → C.V, (∀ i, i ≤ n → α i = β i) → G α = G β) :
    (∫⁻ α, G α (α (n+1)) ∂C.states x) =
    ∫⁻ α, ∑ z, G α z * ENNReal.ofReal (C.jumpP (α n) z) ∂C.states x := by
  let H := fun (z : C.V) (h : (i : Iic n) → C.V) =>
    G (fun i => if hi : i ≤ n then h ⟨i,mem_Iic.mpr hi⟩ else x) z
  have mH (z) : Measurable (H z) := measurable_of_countable _
  have eq (z : C.V) (α : ℕ → C.V) : H z (fun i => α i) = G α z := by
    unfold H
    apply congrFun
    apply locality
    intro i hi
    simp [hi]
  have mG (z) : Measurable (fun α => G α z) := by
    simp_rw [← eq z]
    exact (mH z).comp (show Measurable (fun α : ℕ → C.V => fun i : Iic n => α i) by fun_prop)
  let g := fun z w : C.V => if w=z then (1 : ℝ≥0∞) else 0
  have lhs (α : ℕ → C.V) : G α (α (n+1)) = ∑ z, G α z * g z (α (n+1)) := by
    simp [g,mul_ite]
  simp_rw [lhs]
  rw [lintegral_finsetSum univ (f := fun z (α : ℕ → C.V) => G α z * g z (α (n+1))) (fun z _ => (mG z).mul
    ((measurable_of_countable (g z)).comp (measurable_pi_apply _))),
    lintegral_finsetSum univ (f := fun z (α : ℕ → C.V) => G α z * ENNReal.ofReal (C.jumpP (α n) z)) (fun z _ => (mG z).mul
    ((measurable_of_countable (fun w => ENNReal.ofReal (C.jumpP w z))).comp (measurable_pi_apply n)))]
  refine sum_congr rfl fun z _ => ?_
  have e := Coal.lintegral_chain_succ (s₀ := x) (Coal.jump_prob (Coal.walk_ne_top C.R)) n (mH z) (g z)
  simp_rw [eq] at e
  rw [e]
  exact lintegral_congr fun α => congrArg (G α z * ·) (C.jump_single (α n) z)

def errorMass (x y : C.V) (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ α, ENNReal.ofReal (C.remainder α n y t) ∂C.states x

theorem error_step (x y : C.V) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    C.errorMass x y t n =
      Coal.ctmc (Coal.walkRate C.R) x (C.visit n y t) + C.errorMass x y t (n+1) := by
  let : IsProbabilityMeasure exponentials := exp_prob
  let G := fun (α : ℕ → C.V) z => ENNReal.ofReal (C.foldWait α (n+1) (C.trans z y) t)
  have locality (α β : ℕ → C.V) (h : ∀ i, i ≤ n → α i = β i) : G α = G β := by
    funext z
    unfold G
    rw [C.fold_prefix (α := α) (β := β) (n+1) (fun i hi => h i (by omega))]
  have occ : Measurable (fun α => ENNReal.ofReal (C.occupied α n y t)) := by
    have eq (α : ℕ → C.V) : ENNReal.ofReal (C.occupied α n y t) =
        exponentials (Prod.mk α ⁻¹' C.visit n y t) := by
      rw [← C.visit_law _ _ _ _ ht,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [eq]
    exact measurable_measure_prodMk_left (C.measurable_visit _ _ _)
  rw [C.visit_probability _ _ _ _ ht]
  change _ = _ + ∫⁻ α, G α (α (n+1)) ∂C.states x
  rw [C.average_next x n G locality,← lintegral_add_left occ]
  refine lintegral_congr fun α => ?_
  have ho : 0 ≤ C.occupied α n y t := by
    rw [← C.visit_law _ _ _ _ ht]; exact measureReal_nonneg
  have nn (z) := (C.fold_bounds α z y (n+1) ht t ⟨ht,le_rfl⟩).1
  have h (z) (_ : z ∈ univ) := mul_nonneg (C.jump_nn (α n) z) (nn z)
  rw [C.decompose_wait,ENNReal.ofReal_add ho (sum_nonneg h),ENNReal.ofReal_sum_of_nonneg h]
  refine congrArg (_ + ·) (sum_congr rfl fun z _ => ?_)
  rw [ENNReal.ofReal_mul (C.jump_nn _ _),mul_comm]
end Mixing.Chain
