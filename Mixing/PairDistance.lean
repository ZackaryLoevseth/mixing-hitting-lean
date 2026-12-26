module

public import Mixing.PairTimes

@[expose] public section

noncomputable section
open Finset
namespace Mixing
namespace Chain.PairData
variable {C : Chain} {x y : C.V} {p r : ℝ} (D : C.PairData x y p r)
include D

theorem tv_pair (μ ν : C.V → ℝ) (e : μ x + μ y = ν x + ν y) :
    C.tv μ ν = |μ x - ν x| := by
  refine le_antisymm (ciSup_le fun A => ?_) ?_
  · have val (g : C.V → ℝ) : ∑ z ∈ A, g z =
        (if x ∈ A then g x else 0) + (if y ∈ A then g y else 0) := by
      calc
        _ = ∑ z ∈ univ.filter (· ∈ A), g z := by simp
        _ = _ := by rw [sum_filter, D.all, sum_pair D.ne]
    rw [val μ, val ν]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, e, abs_nonneg]
    rw [show μ y - ν y = -(μ x - ν x) by linarith, abs_neg]
  · simpa [tv] using (le_ciSup (Set.finite_range (fun A : Finset C.V =>
      |∑ z ∈ A, μ z - ∑ z ∈ A, ν z|)).bddAbove {x})

theorem distances (t : ℝ) :
    C.d t = (1-p)*Real.exp (-r*t) ∧ C.dbar t = Real.exp (-r*t) ∧
    C.sep t = Real.exp (-r*t) ∧ C.u t = (1-p)/p * Real.exp (-r*t) := by
  let q := Real.exp (-r*t)
  have qp : 0 < q := Real.exp_pos _
  have pp := D.pos
  have ph := D.half
  have py : 0 < 1-p := by linarith
  have xx : C.P t x x = p + (1-p)*q := by rw [D.transition, ite_eq_left rfl, pi, D.px]; unfold q; ring
  have xy : C.P t x y = 1-p - (1-p)*q := by rw [D.transition, ite_eq_right D.ne, pi, D.py]; unfold q; ring
  have yx : C.P t y x = p - p*q := by rw [D.transition, ite_eq_right D.ne.symm, pi, D.px]; unfold q; ring
  have yy : C.P t y y = 1-p + p*q := by rw [D.transition, ite_eq_left rfl, pi, D.py]; unfold q; ring
  have dx : C.P t x x / C.pi x - 1 = (1-p)/p*q := by rw [xx, pi, D.px]; field_simp; ring
  have dy : C.P t y y / C.pi y - 1 = p/(1-p)*q := by rw [yy, pi, D.py]; field_simp; ring
  have dxy : C.P t x y / C.pi y - 1 = -q := by rw [xy, pi, D.py]; field_simp; ring
  have dyx : C.P t y x / C.pi x - 1 = -q := by rw [yx, pi, D.px]; field_simp; ring
  have lo : p/(1-p)*q ≤ q := mul_le_of_le_one_left qp.le (by field_simp; linarith)
  have hi : q ≤ (1-p)/p*q := le_mul_of_one_le_left qp.le (by field_simp; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d, D.pairSup, D.tv_pair _ _ (by rw [xx, xy, pi, D.px, D.py]; ring),
      D.tv_pair _ _ (by rw [yx, yy, pi, D.px, D.py]; ring), xx, yx, pi, D.px,
      add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos (mul_pos py qp),
      abs_of_pos (mul_pos pp qp), max_eq_left (by nlinarith)]
  · rw [dbar, D.pairSup, D.pairSup, D.pairSup]
    have mx : C.P t x x + C.P t x y = C.P t y x + C.P t y y := by rw [xx, xy, yx, yy]; ring
    rw [D.tv_pair _ _ rfl, D.tv_pair _ _ mx, D.tv_pair _ _ mx.symm, D.tv_pair _ _ rfl,
      xx, yx, sub_self, sub_self, abs_zero, abs_sub_comm (p-p*q),
      show p+(1-p)*q - (p-p*q) = q by ring, abs_of_pos qp, max_eq_right qp.le,
      max_eq_left qp.le, max_self]
  · rw [sep, D.pairSup, D.pairSup, D.pairSup]
    change _ = q
    rw [max_eq_right (show 1-C.P t x x/C.pi x ≤ 1-C.P t x y/C.pi y by linarith),
        max_eq_left (show 1-C.P t y y/C.pi y ≤ 1-C.P t y x/C.pi x by
          linarith [show 0 ≤ p/(1-p)*q by positivity])]
    rw [show 1-C.P t x y/C.pi y = q by linarith, show 1-C.P t y x/C.pi x = q by linarith, max_self]
  · rw [u, D.pairSup, D.pairSup, D.pairSup, dx, dy, dxy, dyx, abs_neg, abs_of_pos qp,
      abs_of_pos (by positivity : 0 < (1-p)/p*q), abs_of_pos (by positivity : 0 < p/(1-p)*q),
      max_eq_left hi, max_eq_left lo, max_eq_left hi]
end Chain.PairData

theorem two_state_formula : TwoStateFormula := by
  refine ⟨two_exists, ?_⟩
  intro C p r h
  obtain ⟨x, y, D⟩ := Chain.pair_data h
  obtain ⟨a,b,c,d⟩ := D.times
  exact ⟨a,b,c,d,D.lam_second, fun t _ => D.distances t⟩
end Mixing
