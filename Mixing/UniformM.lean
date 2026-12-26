module

public import Mixing.Envelope

@[expose] public section

noncomputable section
open Finset
namespace Mixing

/-- Theorem 1.4, (1.6). Use p = 1/(1+λM) separately in each summand. -/
theorem uniform_M : UniformM := by
  intro C t ht
  obtain ⟨x, hx, _⟩ := C.diagonal_max t
  have hm : 0 < C.M := by linarith [C.times.pos, C.times.mean]
  have env := envelope ht hm (uM t C.M) (fun _ _ => le_rfl)
  let b := peak (uM t C.M)
  have b0 : 0 ≤ b := by
    apply le_trans _ (env (1/2) ⟨by norm_num, le_rfl⟩)
    unfold uM
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  have term (j : C.V) (hj : j ∈ C.modes) : C.l j * C.M * C.q t j ≤ b := by
    have ge : 1 ≤ C.l j * C.M := (div_le_iff₀ hm).mp (C.gap j hj).2.2
    let p := 1 / (1 + C.l j * C.M)
    have den : 0 < 1 + C.l j * C.M := by linarith
    have hp : 0 < p := one_div_pos.mpr den
    have hp' : p ≤ 1/2 := (div_le_iff₀ den).mpr (by linarith)
    have r : (1-p)/p = C.l j * C.M := by
      unfold p
      field_simp
      ring
    have ex : -((1-p)*t)/(p*C.M) = -C.l j*t := by
      rw [div_eq_iff (mul_pos hp hm).ne']
      linear_combination -t * (div_eq_iff hp.ne').mp r
    refine le_trans (le_of_eq ?_) (env p ⟨hp, hp'⟩)
    rw [uM, r, ex]
    rfl
  refine hx.trans ?_
  calc
    C.k t x ≤ ∑ j ∈ C.modes, (C.f j x)^2 / C.l j * (b / C.M) := by
      apply sum_le_sum
      intro j hj
      have hl := C.modeFacts.pos j hj
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hl hm)]
      convert mul_le_mul_of_nonneg_left (term j hj) (sq_nonneg (C.f j x)) using 1
      ring
    _ = C.Hpi x * (b / C.M) := by rw [← sum_mul, ← C.greenFacts.mean]
    _ ≤ C.M * (b / C.M) :=
      mul_le_mul_of_nonneg_right (C.times.maxMean x) (div_nonneg b0 hm.le)
    _ = b := by field_simp
end Mixing
