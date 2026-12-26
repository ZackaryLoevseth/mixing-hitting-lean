module

public import Mixing.FirstTransition

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Mixing.Chain
open AHT
variable (C : Chain)

def foldWait (α : ℕ → C.V) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => sm (C.spanAt (α n)) (foldWait α n f)

theorem fold_cont (α : ℕ → C.V) (n : ℕ) {f : ℝ → ℝ} (h : Continuous f) :
    Continuous (C.foldWait α n f) := by
  induction n with
  | zero => exact h
  | succ n ih => exact csm (C.span_pos _) ih

theorem fold_prefix {α β : ℕ → C.V} (n : ℕ) (eq : ∀ i, i < n → α i = β i) (f : ℝ → ℝ) :
    C.foldWait α n f = C.foldWait β n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [foldWait,foldWait,eq n (Nat.lt_succ_self _),ih (fun i hi => eq i (by omega))]

theorem fold_cdf (α : ℕ → C.V) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    F (range n) (fun i => C.spanAt (α i)) t = C.foldWait α n (fun _ => 1) t := by
  induction n generalizing t with
  | zero =>
    let : IsProbabilityMeasure exponentials := exp_prob
    simp [F,total,ht,foldWait]
  | succ n ih =>
    rw [range_add_one,foldWait]
    exact AHT.extend (notMem_range_self) (fun i _ => (C.span_pos (α i)).le)
      (C.span_pos _) ih t ht

theorem sm_linear {f g h : ℝ → ℝ} {c a : ℝ} (ha : 0 < a) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    sm a (fun t => (f t - g t)*c+h t) =
    fun t => (sm a f t-sm a g t)*c+sm a h t := by
  apply sm_unique ha (by fun_prop) (by simp)
  intro t
  convert! ((((dsm ha hf t).fun_sub (dsm ha hg t)).mul_const c).fun_add (dsm ha hh t)) using 1
  unfold flux
  ring

theorem fold_transition (α : ℕ → C.V) (x y : C.V) (n : ℕ) :
    C.foldWait α n (C.trans x y) = fun t =>
      (C.foldWait α n (fun _ => 1) t - sm (C.spanAt x) (C.foldWait α n (fun _ => 1)) t)*
        (if x=y then 1 else 0) +
      ∑ z, C.jumpP x z * sm (C.spanAt x) (C.foldWait α n (C.trans z y)) t := by
  induction n with
  | zero => exact C.first_transition x y
  | succ n ih =>
    have a := C.span_pos (α n)
    have b := C.span_pos x
    have u := C.fold_cont α n (continuous_const (y := (1:ℝ)))
    have v (z : C.V) := C.fold_cont α n (show Continuous (C.trans z y) from C.transition_continuous z y)
    have v' (z : C.V) := csm b (v z)
    simp only [foldWait,ih]
    rw [sm_linear a u (csm b u) (by fun_prop),smooth_sum _ _ v' a, AHT.commute a b u]
    simp_rw [fun z => AHT.commute a b (v z)]

def remainder (α : ℕ → C.V) (n : ℕ) (y : C.V) (t : ℝ) :=
  C.foldWait α n (C.trans (α n) y) t

def occupied (α : ℕ → C.V) (n : ℕ) (y : C.V) (t : ℝ) :=
  (C.foldWait α n (fun _ => 1) t - C.foldWait α (n+1) (fun _ => 1) t)*(if α n=y then 1 else 0)

theorem decompose_wait (α : ℕ → C.V) (n : ℕ) (y : C.V) (t : ℝ) :
    C.remainder α n y t = C.occupied α n y t +
      ∑ z, C.jumpP (α n) z * C.foldWait α (n+1) (C.trans z y) t :=
  congrFun (C.fold_transition α (α n) y n) t

end Mixing.Chain
