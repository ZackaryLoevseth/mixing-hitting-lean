module

public import Mixing.WaitFold

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Mixing.Chain
open AHT
variable (C : Chain)

theorem trans_bounds (x y : C.V) {t : ℝ} (ht : 0 ≤ t) :
    C.trans x y t ∈ Set.Icc 0 1 :=
  ⟨C.P_nonnegative ht x y, (single_le_sum (fun z _ => C.P_nonnegative ht x z)
    (mem_univ y)).trans_eq (C.row_mass t x)⟩

def maxOut := ∑ x, C.R.out x
def ratio (T : ℝ) := 1 - Real.exp (-(T*C.maxOut))

theorem ratio_bounds {T : ℝ} (hT : 0 ≤ T) : C.ratio T ∈ Set.Ico 0 1 := by
  have hm : 0 ≤ C.maxOut := sum_nonneg fun x _ => (C.total_pos x).le
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT hm))),
    sub_lt_self _ (Real.exp_pos _)⟩

theorem wait_contract {T M : ℝ} (hm : 0 ≤ M) (x : C.V) {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ s ∈ Set.Icc 0 T, f s ∈ Set.Icc 0 M) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    sm (C.spanAt x) f t ∈ Set.Icc 0 (M*C.ratio T) := by
  have a := C.span_pos x
  have b := div_nonneg ht.1 a.le
  have range' (z : ℝ) (hz : z ∈ Set.Icc 0 (t/C.spanAt x)) :
      f (t-C.spanAt x*z) ∈ Set.Icc 0 M :=
    hf _ ⟨sub_nonneg.mpr ((le_div_iff₀' a).mp hz.2),
      (sub_le_self _ (mul_nonneg a.le hz.1)).trans ht.2⟩
  rw [sm_conv a]
  refine ⟨intervalIntegral.integral_nonneg b (fun z hz =>
    mul_nonneg (Real.exp_pos _).le (range' z hz).1),?_⟩
  have ex (u : ℝ) : (∫ z in (0:ℝ)..u, Real.exp (-z)) = 1-Real.exp (-u) := by
    simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := u) Real.exp 0).trans
      (integral_exp (a := 0-u) (b := 0-0))
  calc
    _ ≤ ∫ z in (0:ℝ)..(t/C.spanAt x), M*Real.exp (-z) := by
      apply intervalIntegral.integral_mono_on b
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact fun z hz => (mul_le_mul_of_nonneg_left (range' z hz).2 (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    _ ≤ M*C.ratio T := by
      rw [intervalIntegral.integral_const_mul,ex,ratio]
      apply mul_le_mul_of_nonneg_left _ hm
      apply sub_le_sub_left
      rw [Real.exp_le_exp,neg_le_neg_iff,spanAt,div_inv_eq_mul]
      exact mul_le_mul ht.2 (single_le_sum (fun z _ => (C.total_pos z).le) (mem_univ x))
        (C.total_pos x).le (ht.1.trans ht.2)

theorem fold_bounds (α : ℕ → C.V) (x y : C.V) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Set.Icc 0 T, C.foldWait α n (C.trans x y) t ∈ Set.Icc 0 (C.ratio T ^ n) := by
  induction n with
  | zero =>
    simp only [foldWait,pow_zero]
    exact fun t ht => C.trans_bounds x y ht.1
  | succ n ih =>
    rw [pow_succ]
    exact C.wait_contract (pow_nonneg (C.ratio_bounds hT).1 n) (α n)
      (C.fold_cont α n (C.transition_continuous x y)) ih

end Mixing.Chain
