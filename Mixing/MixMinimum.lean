module

public import Mixing.Equality

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem Chain.transition_continuous (C : Chain) (x y : C.V) : Continuous fun t => C.P t x y := by
  have e (t : ℝ) := (div_eq_iff (C.R.pi_pos y).ne').mp (C.kernel t x y)
  simp_rw [e]
  unfold Chain.synth Chain.q
  fun_prop

theorem Chain.distance_closed (C : Chain) (ε : ℝ) : IsClosed (mixingSet C.d ε) := by
  let S := fun (x : C.V) (A : Finset C.V) =>
    {t : ℝ | |∑ z ∈ A, C.P t x z - ∑ z ∈ A, C.pi z| ≤ ε}
  have eq : mixingSet C.d ε = Set.Ici 0 ∩ ⋂ x, ⋂ A, S x A := by
    ext t
    simp only [mixingSet, S, Set.mem_setOf, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter,
      Chain.d, Chain.tv, ciSup_le_iff (Set.finite_range _).bddAbove]
  rw [eq]
  refine isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun A => ?_)
  apply isClosed_le _ continuous_const
  exact ((continuous_finsetSum _ fun z _ => C.transition_continuous x z).sub continuous_const).abs

theorem optimal_d (a : Chain → ℝ) (ε c : ℝ) (upper : ∀ C, c*a C ∈ mixingSet C.d ε)
    (lower : ∀ b : ℝ, (∀ C, ∃ t ∈ mixingSet C.d ε, t ≤ b*a C) → c ≤ b) :
    optimal (fun _ => True) a Chain.d ε c := by
  have least (C : Chain) : IsLeast (mixingSet C.d ε) (mix C.d ε) :=
    (C.distance_closed ε).isLeast_csInf ⟨_,upper C⟩ ⟨0,fun _ h => h.1⟩
  exact ⟨fun C _ => least C, fun C _ => (least C).2 (upper C),
    fun b h => lower b fun C => ⟨_,(least C).1,h C trivial⟩⟩

theorem profile_iff {s ε u : ℝ} (hs : 0 < s) (he : 0 < ε) :
    s * Real.exp (-u) ≤ ε ↔ Real.log (s/ε) ≤ u := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    Real.log_le_iff_le_exp (div_pos hs he), div_le_iff₀ he, mul_comm ε]

theorem two_lower {p k ε b : ℝ} (hp : p ∈ probs) (hk : 0 < k) (he : 0 < ε)
    (a : Chain → ℝ) (scale : ∀ C, Two C p (1/k) → a C = 1)
    (hb : ∀ C, ∃ t ∈ mixingSet C.d ε, t ≤ b*a C) : k*Real.log ((1-p)/ε) ≤ b := by
  obtain ⟨C,hC⟩ := two_exists p hp (1/k) (by positivity)
  obtain ⟨t,⟨ht,hd⟩,h⟩ := hb C
  rw [scale C hC, mul_one] at h
  have e := (two_state_formula.2 C _ _ hC).2.2.2.2.2 t ht
  rw [e.1, show -(1/k)*t = -(t/k) by ring, profile_iff (by linarith [hp.2]) he] at hd
  linarith [(le_div_iff₀ hk).mp hd]

theorem profile_optimal (a : Chain → ℝ) (k : ℝ → ℝ) (ε α : ℝ) (he : 0 < ε)
    (ha : ∀ C, 0 < a C) (hα : 0 < α)
    (hk : ∀ p ∈ probs, 0 < k p ∧ k p ≤ 1)
    (scale : ∀ p ∈ probs, ∀ C, Two C p (1/k p) → a C = 1)
    (cut : ∃ p ∈ probs, α ≤ k p * Real.log ((1-p)/ε))
    (upper : ∀ C t, α*a C ≤ t →
      C.d t ≤ peak (fun p => (1-p)*Real.exp (-(t/a C/k p)))) :
    optimal (fun _ => True) a Chain.d ε (peak fun p => k p * Real.log ((1-p)/ε)) := by
  let g := fun p => k p * Real.log ((1-p)/ε)
  have bound : BddAbove (g '' probs) := by
    refine ⟨1/ε, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have pos : 0 < 1-p := by linarith [hp.2]
    have le : Real.log ((1-p)/ε) ≤ 1/ε := by
      linarith [Real.log_le_sub_one_of_pos (div_pos pos he),
        div_le_div_of_nonneg_right (by linarith [hp.1] : 1-p ≤ 1) he.le]
    exact (mul_le_mul_of_nonneg_left le (hk p hp).1.le).trans
      (mul_le_of_le_one_left (by positivity) (hk p hp).2)
  obtain ⟨p,hp,cutp⟩ := cut
  have cp : α ≤ peak g := cutp.trans (le_csSup bound ⟨p,hp,rfl⟩)
  apply optimal_d
  · intro C
    have ac := ha C
    refine ⟨(mul_pos (hα.trans_le cp) ac).le, ?_⟩
    apply (upper C _ (mul_le_mul_of_nonneg_right cp ac.le)).trans
    refine csSup_le ⟨_,p,hp,rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [profile_iff (by linarith [hz.2]) he, mul_div_cancel_right₀ _ ac.ne',
      le_div_iff₀ (hk z hz).1, mul_comm]
    exact le_csSup bound ⟨z,hz,rfl⟩
  · intro b hb
    refine csSup_le ⟨_,p,hp,rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    exact two_lower hz (hk z hz).1 he a (scale z hz) hb
end Mixing
