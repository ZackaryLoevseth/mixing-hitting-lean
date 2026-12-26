module

public import Mixing.UniformT

@[expose] public section

noncomputable section
open Finset
namespace Mixing

/-- Equation (6.1), in a form avoiding square roots. -/
theorem variation_L2 (C : Chain) (t b : ℝ) (hb : 0 ≤ b) (hu : C.u (2*t) ≤ b^2) :
    C.d t ≤ 1/2 * b := by
  refine ciSup_le fun x => ciSup_le fun A => ?_
  let w := C.synth (C.amp t x)
  have dens (z : C.V) : C.R.pi z * w z = C.P t x z - C.pi z := by
    have h := (div_eq_iff (C.R.pi_pos z).ne').mp (C.kernel t x z)
    change C.P t x z = (1 + w z) * C.pi z at h
    unfold Chain.pi at *
    linarith
  let g : C.V → ℝ := fun z => if z ∈ A then w z else -w z
  have eg : C.R.E g = 2 * ((∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.pi z) := by
    have hz : C.R.E w = 0 := C.expansion.mean _
    have eq : C.R.E g + C.R.E w = 2 * ((∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.pi z) := by
      rw [← C.R.E_add, ← sum_sub_distrib, mul_sum]
      unfold Coal.Rev.E
      rw [← sum_subset (subset_univ A) (fun z _ hn => by simp [g, hn])]
      refine sum_congr rfl fun z hz' => ?_
      simp only [g, ite_eq_left hz']
      linarith [dens z]
    rwa [hz, add_zero] at eq
  have v := C.R.sq_E_mul_le (h := fun _ => 1) (fun _ => zero_lt_one) g
  have gs (z : C.V) : (g z)^2 = (w z)^2 := by unfold g; split <;> ring
  simp only [C.R.E_const, gs, one_mul, div_one, eg, w, C.expansion.norm] at v
  have diag : ∑ j ∈ C.modes, C.amp t x j ^ 2 = C.P (2*t) x x / C.pi x - 1 := by
    rw [C.kernel, add_sub_cancel_left]
    refine sum_congr rfl fun j _ => ?_
    unfold Chain.amp Chain.q
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show -C.l j * t + -C.l j * t =
        -C.l j * (2*t) by ring]
    ring
  have h : C.P (2*t) x x / C.pi x - 1 ≤ C.u (2*t) :=
    (le_abs_self _).trans ((le_ciSup (Set.finite_range (fun y => |C.P (2*t) x y / C.pi y - 1|)).bddAbove x).trans
      (le_ciSup (Set.finite_range (fun a => ⨆ y, |C.P (2*t) a y / C.pi y - 1|)).bddAbove x))
  rw [diag] at v
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith [v.trans (h.trans hu)]) (by positivity)

/-- Large time comparison, also used for the h estimate. -/
theorem rate_max {u a : ℝ} (hu : 1 ≤ u) (ha : 1 ≤ a) :
    a * Real.exp (-(a-1)*u) ≤ 1 := by
  have le : a ≤ Real.exp ((a-1)*u) :=
    le_trans (by nlinarith) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

theorem variation_M (C : Chain) (t : ℝ) (ht : C.M / 2 ≤ t) :
    C.d t ≤ 1/2 * Real.exp (-t/C.M) := by
  have hm : 0 < C.M := by linarith [C.times.pos, C.times.mean]
  apply variation_L2 C t _ (Real.exp_pos _).le
  apply (uniform_M C (2*t) (by linarith)).trans
  refine csSup_le ⟨_, 1/2, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp0 : 0 < p := hp.1
  have h := rate_max (show 1 ≤ 2*t/C.M by rw [le_div_iff₀ hm]; linarith)
    (show 1 ≤ (1-p)/p by rw [le_div_iff₀ hp0]; linarith [hp.2])
  rw [sq, ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (Real.exp_pos _).le h)
  rw [mul_assoc, ← Real.exp_add]
  unfold uM
  congr 2
  field_simp
  ring
end Mixing
