module

public import Mixing.MixedBound

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing
namespace AHT

theorem choose_k {s : Finset ℕ} {a : ℕ → ℝ} {x : ℝ} (ha : a ∈ simplex s) (hx : 0 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ s.card ∧ 1 - F s a x ≤ S k x := by
  obtain ⟨b,hb,h⟩ := attains x ⟨a,ha⟩
  have h₁ : 1 - F s a x ≤ 1 - F s b x := sub_le_sub_left (h a ha) _
  rcases alternatives hb hx h with ⟨k,hk,hk',eq⟩|⟨k,hk,hk',p,hp,hp',eq⟩
  · exact ⟨k,hk,hk',h₁.trans_eq eq⟩
  cases k with
  | zero => omega
  | succ n =>
    have q : p < last n := by simpa [last,show (n:ℝ)+1+1=n+2 by ring] using hp'
    have le := (h₁.trans_eq eq).trans (mixed_bound n hx hp q)
    rcases le_max_iff.mp le with u|v
    · exact ⟨n+1,by omega,by omega,u⟩
    · exact ⟨n+2,by omega,by omega,v⟩

/-- The exponential-sum inequality of Lemma 2.3 for any finite support. -/
theorem abbe_huang_telatar (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hs : ∑ i ∈ s, a i = 1) (x : ℝ) (hx : 0 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ s.card ∧
      exponentials.real {ω | x < ∑ i ∈ s, a i * ω i} ≤ S k x := by
  let : IsProbabilityMeasure exponentials := exp_prob
  let b := fun i => if i ∈ s then a i else 0
  have e (i) (hi : i ∈ s) : b i = a i := if_pos hi
  have ok : b ∈ simplex s := by
    refine ⟨fun i => ?_,(sum_congr rfl e).trans hs⟩
    by_cases hi : i ∈ s
    · rw [e i hi]
      exact ⟨ha i hi,(single_le_sum ha hi).trans_eq hs⟩
    · simp [b,hi]
  obtain ⟨k,hk,hl,h⟩ := choose_k ok hx
  rw [same b e] at h
  refine ⟨k,hk,hl,?_⟩
  change exponentials.real {ω | x < total s a ω} ≤ _
  rw [show {ω | x < total s a ω} = {ω | total s a ω ≤ x}ᶜ by ext; simp,
    measureReal_compl (measurableSet_le (by unfold total; fun_prop) measurable_const),
    probReal_univ]
  exact h

end AHT

theorem spectral_best (C : Chain) (t : ℝ) (ht : 0 ≤ t) :
    spectralTail C t ≤ bestS C.n (t/C.tau) := by
  rcases ht.eq_or_lt with rfl|hp
  · exact C.spectral_zero
  obtain ⟨k,hk,hm,e⟩ := AHT.choose_k C.alpha_ok (div_pos hp C.tau_pos)
  rw [card_range] at hm
  let j : Fin (C.n-1) := ⟨k-1,by omega⟩
  have g := le_ciSup (f := fun i : Fin (C.n-1) => S (i.val+1) (t/C.tau))
    (Set.finite_range _).bddAbove j
  rw [show j.val+1 = k from Nat.sub_add_cancel hk] at g
  rw [C.normalized_tail]
  exact e.trans g

theorem bounds_1_4 (C : Chain) (t : ℝ) (ht : 0 ≤ t) :
    C.sep t ≤ spectralTail C t ∧ spectralTail C t ≤ bestS C.n (t / C.tau) :=
  ⟨sep_spectral C t ht, spectral_best C t ht⟩
end Mixing

