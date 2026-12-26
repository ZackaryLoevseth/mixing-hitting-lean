module

public import Mixing.Below

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Mixing.Chain
open AHT
variable (C : Chain)

theorem total_pos (x : C.V) : 0 < C.R.out x := by
  let _ : Nontrivial C.V := Fintype.one_lt_card_iff_nontrivial.mp C.size
  obtain ⟨z,hz⟩ := exists_ne x
  have e := C.hit_system.step x z hz.symm
  unfold Coal.Rev.L at e
  simp_rw [mul_sub] at e
  rw [sum_sub_distrib,← sum_mul] at e
  have nn : 0 ≤ ∑ y, C.R.q x y * C.H y z :=
    sum_nonneg fun y _ => mul_nonneg (C.R.q_nonneg x y) (C.hit_system.nonneg C.irr y z)
  exact pos_of_mul_pos_left (show 0 < C.R.out x * C.H x z by unfold Coal.Rev.out; linarith)
    (C.hit_system.nonneg C.irr x z)

def spanAt (x : C.V) := (C.R.out x)⁻¹
def jumpP (x y : C.V) := C.spanAt x * C.R.q x y
def trans (x y : C.V) (t : ℝ) := C.P t x y

theorem span_pos (x : C.V) : 0 < C.spanAt x := inv_pos.mpr (C.total_pos x)
theorem jump_nn (x y : C.V) : 0 ≤ C.jumpP x y :=
  mul_nonneg (C.span_pos x).le (C.R.q_nonneg x y)

theorem dtrans (x y : C.V) (t : ℝ) :
    HasDerivAt (C.trans x y)
      (((∑ z, C.jumpP x z*C.trans z y t)-C.trans x y t)/C.spanAt x) t := by
  have full (z : C.V) (s : ℝ) :
      C.trans z y s = ∑ m, C.q s m*C.f m z*C.f m y*C.pi y := by
    rw [← sum_mul,← add_sum_erase _ _ (mem_univ C.base),
      show C.q s C.base = 1 by simp [q,C.modeFacts.zero],one_mul,C.modeFacts.constant]
    exact (div_eq_iff (C.R.pi_pos y).ne').mp (C.kernel s z y)
  have act : ((∑ z, C.jumpP x z*C.trans z y t)-C.trans x y t)/C.spanAt x =
      ∑ z, C.Q x z*C.trans z y t := by
    rw [C.Q_action]
    unfold jumpP Coal.Rev.L
    simp_rw [mul_sub,mul_assoc]
    rw [sum_sub_distrib,← sum_mul,← mul_sum]
    change (C.spanAt x * _ - _) / C.spanAt x = -(C.R.out x * _ - _)
    unfold spanAt
    have := C.total_pos x
    field_simp
    <;> ring
  rw [act,show C.trans x y = _ from funext (full x)]
  simp_rw [full,mul_sum]
  rw [sum_comm]
  refine HasDerivAt.fun_sum (A := fun m s => C.q s m*C.f m x*C.f m y*C.pi y) ?_
  intro m _
  simp_rw [← mul_assoc,← sum_mul,mul_right_comm (C.Q x _) (C.q t m),← sum_mul,
    C.Q_action,C.basisData.eigen]
  unfold q
  convert! (((((hasDerivAt_id' t).const_mul (-C.l m)).exp).mul_const (C.f m x)).mul_const
    (C.f m y)).mul_const (C.pi y) using 1
  ring

theorem smooth_sum {ι : Type} [Fintype ι] (w : ι → ℝ) (u : ι → ℝ → ℝ)
    (hu : ∀ z, Continuous (u z)) {a : ℝ} (ha : 0 < a) :
    sm a (fun t => ∑ z, w z*u z t) = fun t => ∑ z, w z*sm a (u z) t := by
  apply sm_unique ha (by fun_prop) (by simp)
  intro t
  rw [← sum_sub_distrib,sum_div]
  refine HasDerivAt.fun_sum (A := fun z s => w z*sm a (u z) s) ?_
  intro z _
  convert! (dsm ha (hu z) t).const_mul (w z) using 1
  unfold flux
  ring

theorem first_transition (x y : C.V) :
    C.trans x y = fun t => (1 - sm (C.spanAt x) (fun _ => 1) t)*(if x=y then 1 else 0) +
      ∑ z, C.jumpP x z * sm (C.spanAt x) (C.trans z y) t := by
  have a := C.span_pos x
  have ct (z : C.V) : Continuous (C.trans z y) := C.transition_continuous z y
  have h : sm (C.spanAt x) (fun t => ∑ z, C.jumpP x z * C.trans z y t) =
      fun t => C.trans x y t - (1 - sm (C.spanAt x) (fun _ => 1) t)*(if x=y then 1 else 0) := by
    apply sm_unique a (by fun_prop) (by simp [trans,P,Matrix.one_apply])
    intro t
    convert! (C.dtrans x y t).fun_sub (((dsm a (continuous_const (y := (1:ℝ))) t).const_sub 1).mul_const
      (if x=y then 1 else 0)) using 1
    unfold flux
    ring
  rw [smooth_sum _ _ ct a] at h
  funext t
  exact (eq_add_of_sub_eq' (congrFun h t).symm)
end Mixing.Chain
