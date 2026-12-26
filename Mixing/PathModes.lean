module

public import Mixing.PathTimes

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem Chain.affine_modes (C : Chain) (t A B : ℝ)
    (h : ∀ m ∈ C.modes, C.q t m = A + B*C.l m) (x y : C.V) :
    C.P t x y = (1-A)*C.pi y + A*(if x=y then 1 else 0) - B*C.Q x y := by
  have row : ∑ m ∈ C.modes, C.f m x*C.f m y*C.pi y = (if x=y then 1 else 0)-C.pi y := by
    have u := C.basisData.row x y
    rw [← add_sum_erase _ _ (mem_univ C.base),C.modeFacts.constant,one_mul] at u
    unfold modes
    linarith only [u]
  have act : ∑ m ∈ C.modes, C.l m*C.f m x*C.f m y*C.pi y = -C.Q x y := by
    calc
      _ = ∑ m, C.l m*C.f m x*C.f m y*C.pi y := by
        rw [← add_sum_erase _ _ (mem_univ C.base)]
        simp [C.modeFacts.zero,modes]
      _ = -∑ z, C.Q x z * ∑ m, C.f m z*C.f m y*C.pi y := by
        simp only [mul_sum]
        rw [sum_comm (s := univ) (t := univ) (f := fun z m => C.Q x z * (C.f m z*C.f m y*C.pi y)),← sum_neg_distrib]
        refine sum_congr rfl fun m _ => ?_
        simp_rw [← mul_assoc,← sum_mul,C.Q_action,C.basisData.eigen]
        ring
      _ = _ := by simp [C.basisData.row]
  have e := (div_eq_iff (C.R.pi_pos y).ne').mp (C.kernel t x y)
  rw [e,Chain.synth,add_mul,one_mul,sum_mul]
  calc
    _ = C.pi y + (A * (∑ m ∈ C.modes, C.f m x*C.f m y*C.pi y) +
        B * (∑ m ∈ C.modes, C.l m*C.f m x*C.f m y*C.pi y)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact congrArg (C.pi y + ·) (sum_congr rfl fun m hm => by rw [h m hm]; ring)
    _ = _ := by rw [row,act]; ring

namespace PathData
variable {C : Chain} {i j k : C.V} {a b c r s : ℝ} (D : PathData C i j k a b c r s)
include D

theorem roots {L F : ℝ} (sum : L+F = a*(b+c)*r+(a+b)*c*s) (prod : L*F = a*b*c*r*s)
    (m : C.V) (hm : m ∈ C.modes) : L*C.l m = 1 ∨ F*C.l m = 1 := by
  have u := C.basisData.eigen m i
  have v := C.basisData.eigen m k
  have ha := D.ha
  have hc := D.hc
  have hr := D.hr
  have hs := D.hs
  rw [D.left,div_eq_iff (by positivity)] at u
  rw [D.right,div_eq_iff (by positivity)] at v
  have w := C.modeFacts.centered m hm
  rw [D.mean] at w
  have nz : C.f m k ≠ 0 := by
    intro z
    have y : C.f m j = 0 := by rw [z] at v; linarith
    have x : C.f m i = 0 := by simpa [z,y,ha.ne'] using w
    have n := C.modeFacts.norm m
    rw [D.mean,x,y,z] at n
    norm_num at n
  apply (or_congr sub_eq_zero sub_eq_zero).mp
  rw [← mul_eq_zero]
  apply mul_right_cancel₀ nz
  rw [zero_mul,show (L*C.l m - 1)*(F*C.l m - 1) =
      L*F*(C.l m)^2 - (L+F)*C.l m + 1 by ring,prod,sum]
  linear_combination (1-a*r*C.l m)*w - a*u + (a+b*(1-a*r*C.l m))*v - C.f m k * D.mass

def decayAt (t L : ℝ) := Real.exp (-t/L)
def intercept (t L F : ℝ) := (L*decayAt t L-F*decayAt t F)/(L-F)

theorem endpoints {L F : ℝ} (hL : 0 < L) (hF : 0 < F) (diff : F < L)
    (sum : L+F = a*(b+c)*r+(a+b)*c*s) (prod : L*F = a*b*c*r*s) (t : ℝ) :
    1-C.P t i k/c = intercept t L F ∧
    C.P t k k-C.P t i k = intercept t L F - a*b*r*(decayAt t L - decayAt t F)/(L-F) := by
  have d := sub_pos.mpr diff
  have hc := D.hc
  have hs := D.hs
  let B := L*F*(decayAt t F - decayAt t L)/(L-F)
  have eq := C.affine_modes t (intercept t L F) B (by
    intro m hm
    unfold Chain.q B intercept
    rcases D.roots sum prod m hm with e|e
    · rw [show -C.l m*t = -t/L by rw [eq_div_iff hL.ne']; linear_combination -t*e]
      change decayAt t L = _
      field_simp
      <;> linear_combination F*(decayAt t L-decayAt t F)*e
    · rw [show -C.l m*t = -t/F by rw [eq_div_iff hF.ne']; linear_combination -t*e]
      change decayAt t F = _
      field_simp
      <;> linear_combination L*(decayAt t L-decayAt t F)*e)
  have q0 : C.Q i k = 0 := by
    have u := C.Q_action (fun x => if x=k then 1 else 0) i
    rw [D.left] at u
    simpa [D.ik,D.jk] using u
  have q1 : C.Q k k = -(1/(c*s)) := by
    have u := C.Q_action (fun x => if x=k then 1 else 0) k
    rw [D.right] at u
    simpa [D.jk] using u
  rw [eq i k,eq k k,q0,q1,D.pc,ite_eq_right D.ik,ite_eq_left rfl]
  unfold B
  rw [prod]
  constructor <;> field_simp <;> ring

end PathData
end Mixing
