module

public import Mixing.Quadratic

@[expose] public section

noncomputable section
namespace Mixing

/-- Theorem 1.4, (1.8). For k ≥ q use p = q/(k+q) in the supremum.
The quadratic inequality then compares the two exponential rates directly. -/
theorem uniform_T : UniformT := by
  intro C t ht
  have ht' := C.times.pos
  have env := envelope ht ht' (uT t C.T) (by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1-p := by linarith [hp.2]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hp1.le hp0.le)
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -t / (p * C.T) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left ht.le (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith) ht'.le)
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (mul_pos hp0 ht').le)
  have balanced : Real.exp (-4*t/C.T) ≤ peak (uT t C.T) := by
    apply le_trans _ (env (1/2) ⟨by norm_num, le_rfl⟩)
    unfold uT
    norm_num
    exact le_of_eq (by field_simp)
  obtain ⟨x, hx, hw⟩ := C.diagonal_max t
  apply hx.trans
  by_cases hk : 0 < C.k t x
  · obtain ⟨j, hj, h⟩ := C.quadratic t x hw hk
    have hq : 0 < C.q t j := Real.exp_pos _
    by_cases small : C.k t x ≤ C.q t j
    · refine small.trans (le_trans ?_ balanced)
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (C.gap j hj).1 ht.le
    let k := C.k t x
    let q := C.q t j
    let p := q / (k+q)
    have hk' : 0 < k := hk
    have hq' : 0 < q := hq
    have d : 0 < k + q := by positivity
    have p0 : 0 < p := div_pos hq' d
    have p2 : p ≤ 1/2 := (div_le_iff₀ d).mpr (by
      change ¬ k ≤ q at small
      linarith)
    have rem : 1-p = k/(k+q) := by unfold p; field_simp; ring
    have rate : 1 ≤ C.l j * (p * (1-p) * C.T) := by
      rw [rem]
      unfold p
      change (k+q)^2 ≤ q * (k * C.T) * C.l j at h
      field_simp
      linarith
    have ex : -C.l j * t ≤ -t / (p * (1-p) * C.T) := by
      have rem0 : 0 < 1-p := by linarith
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right rate ht.le]
    refine le_trans ?_ (env p ⟨p0, p2⟩)
    unfold uT
    have eq : k = (1-p)/p * q := by rw [rem]; unfold p; field_simp
    exact eq.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ex)
      (div_nonneg (by linarith) p0.le))
  · exact (le_of_not_gt hk).trans ((Real.exp_pos _).le.trans balanced)

theorem theorem_1_4 : Theorem_1_4 := ⟨uniform_M, uniform_h, uniform_T⟩
end Mixing
