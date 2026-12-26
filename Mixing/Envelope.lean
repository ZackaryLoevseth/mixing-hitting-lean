module

public import Mixing.Diagonal

@[expose] public section

noncomputable section
namespace Mixing

/-- Bound the range before using the real supremum, including as p tends to zero. -/
theorem envelope {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (g : ℝ → ℝ)
    (hg : ∀ p ∈ probs, g p ≤ uM t a p) :
    ∀ p ∈ probs, g p ≤ peak g := by
  have bounded : BddAbove (g '' probs) := by
    refine ⟨a/t, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : 0 < p := hp.1
    let r := (1-p)/p
    have ex : -((1-p)*t)/(p*a) = -(r*t/a) := by unfold r; field_simp
    have le : r*t/a * Real.exp (-(r*t/a)) ≤ 1 := by
      have e : r*t/a ≤ Real.exp (r*t/a) := by linarith [Real.add_one_le_exp (r*t/a)]
      refine (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    apply (hg p hp).trans
    unfold uM
    rw [ex]
    calc
      _ = (a/t) * (r*t/a * Real.exp (-(r*t/a))) := by
        change r * _ = _
        field_simp
      _ ≤ a/t := mul_le_of_le_one_right (by positivity) le
  exact fun p hp => le_csSup bounded ⟨p, hp, rfl⟩
end Mixing
