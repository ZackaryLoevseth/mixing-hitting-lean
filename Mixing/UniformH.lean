module

public import Mixing.Select

@[expose] public section

noncomputable section
open Finset
namespace Mixing

/-- Theorem 1.4, (1.7). Average the actual hitting means against the nonnegative weights. -/
theorem uniform_h : UniformH := by
  intro C t ht
  obtain ⟨x, hx, hw⟩ := C.diagonal_max t
  have w := C.weights t x hw
  have ha : 0 < C.h := by linarith [C.times.pos, C.times.hit]
  have env := envelope ht ha (uh t C.h) (by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1-p := by linarith [hp.2]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hp1.le hp0.le)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hp0 ha).le)
  apply hx.trans
  by_cases h0 : 0 < C.k t x
  · have hsum : ∑ j ∈ C.modes, (C.f j x)^2 * ((C.k t x + C.q t j) / C.l j) ≤ C.k t x * C.h := by
      calc
        _ = ∑ j ∈ C.modes, ∑ y, C.weight t x y *
            (C.green x j * (C.f j x - C.f j y)) := by
          refine sum_congr rfl fun j hj => ?_
          simp_rw [mul_left_comm (C.weight t x _) (C.green x j)]
          rw [← mul_sum, w.first j hj]
          unfold Chain.green
          ring
        _ = ∑ y, C.weight t x y * C.H y x := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_sum, C.greenFacts.hit, C.greenFacts.mean]
          unfold Chain.synth
          rw [← sum_sub_distrib]
          exact congrArg (C.weight t x y * ·) (sum_congr rfl fun j _ => by unfold Chain.green; ring)
        _ ≤ ∑ y, C.weight t x y * C.h :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (C.times.maxHit y x) (w.nn y)
        _ = _ := by rw [← sum_mul, w.mass]
    obtain ⟨j, hj, h⟩ := C.choose_mode t x h0 (fun i => (C.k t x + C.q t i)/C.l i) C.h hsum
    have hl := C.modeFacts.pos j hj
    have hj' : C.k t x + C.q t j ≤ C.q t j * C.h * C.l j := (div_le_iff₀ hl).mp h
    have ge : 2 ≤ C.l j * C.h := (div_le_iff₀ ha).mp (C.gap j hj).2.1
    let p := 1/(C.l j * C.h)
    have hp : 0 < p := one_div_pos.mpr (mul_pos hl ha)
    have hp' : p ≤ 1/2 := (div_le_iff₀ (mul_pos hl ha)).mpr (by linarith)
    have r : (1-p)/p = C.l j*C.h - 1 := by unfold p; field_simp
    have ex : -t/(p*C.h) = -C.l j*t := by unfold p; field_simp
    refine le_trans ?_ (env p ⟨hp, hp'⟩)
    rw [uh, r, ex]
    change C.k t x ≤ (C.l j * C.h - 1) * C.q t j
    linarith
  · refine (le_of_not_gt h0).trans (le_trans ?_ (env (1/2) ⟨by norm_num, le_rfl⟩))
    unfold uh
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
end Mixing
