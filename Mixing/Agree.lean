module

public import Mixing.BridgeLaw

@[expose] public section

noncomputable section
namespace Mixing
open Bridge

theorem agree_5_1 : Lemma_5_1 → SecondReading.Lemma_5_1 := Bridge.gap
theorem agree_1_5 : Theorem_1_5 → SecondReading.Theorem_1_5 := Bridge.sep
theorem agree_1_4 : Theorem_1_4 → SecondReading.Theorem_1_4 := Bridge.uniform
theorem agree_1_6 : Theorem_1_6 → SecondReading.Theorem_1_6 := variation
theorem agree_two : TwoStateFormula → SecondReading.Two_state_formulas := two
theorem agree_equality : EqualityTwo → SecondReading.Equality_two_states := equality
theorem agree_1_7 : Theorem_1_7 → SecondReading.Theorem_1_7 := three
theorem agree_1_8 : Corollary_1_8 → SecondReading.Corollary_1_8 := corHit
theorem agree_7_1 : Proposition_7_1 → SecondReading.Proposition_7_1 := proposition

theorem agree_1_2 (h : Theorem_1_2) : SecondReading.Theorem_1_2 := by
  obtain ⟨⟨b,s⟩,lo,hi,fix⟩ := h
  unfold SecondReading.Theorem_1_2
  simp only [inv, tG, fixedG]
  refine ⟨time cb ct b, ?_, ?_, time cs ct s, ?_⟩
  · norm_num at lo ⊢
    linarith
  · norm_num at hi ⊢
    linarith
  · intro n hn
    exact ⟨fixed cb (fix n hn).1, fixed cs (fix n hn).2⟩

theorem agree_1_3 (h : Corollary_1_3) : SecondReading.Corollary_1_3 := by
  intro ε he he'
  obtain ⟨_,d,b,s,half,small⟩ := h.2 ε he he'
  obtain ⟨x,hx,unique⟩ := h.1
  have root : SecondReading.xOne = x := by
    unfold SecondReading.xOne
    have eq : {u : ℝ | 0 < u ∧ Real.exp u = 1+2*u} = {x} :=
      Set.ext fun u => ⟨fun h => unique u h, fun hu => by
        rw [Set.mem_singleton_iff] at hu
        exact hu.symm ▸ hx⟩
    rw [eq,csInf_singleton]
  rw [factor,root]
  exact ⟨afterTime cd d,afterTime cb b,afterTime cs s,half,small x hx.1 hx.2⟩

theorem Bridge.chain_sup {f : Chain → ℝ → ℝ} {F : SecondReading.Distance}
    (hf : Corresponds f F) (n : ℕ) (x v : ℝ)
    (bd : ∀ C : Chain, C.n = n → f C (x*C.tau) ≤ v)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ C : Chain, C.n = n ∧ v - ε < f C (x*C.tau)) :
    SecondReading.chainSupAtTau F n x = v := by
  have h := approx_sup (fun D : SecondReading.Chain n => F n D (x*SecondReading.tau0 D)) v v
  suffices v ≤ SecondReading.chainSupAtTau F n x ∧ SecondReading.chainSupAtTau F n x ≤ v from
    le_antisymm this.2 this.1
  apply h
  · intro D
    rw [hf (identity D), (identity D).tau]
    exact bd _ (size D)
  · intro ε he
    obtain ⟨C,hc,lt⟩ := approx ε he
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    exact ⟨D,by rw [hf L,L.tau]; exact lt⟩

theorem agree_1_1 (h : Theorem_1_1) : SecondReading.Theorem_1_1 := by
  constructor
  · intro n D t ht
    rw [(identity D).sep, spectral, best, (identity D).tau]
    have e := h.1 (lift D) t ht
    rw [size D] at e
    exact e
  · intro n hn x hx
    obtain ⟨bd,approx⟩ := h.2 n hn x hx
    rw [best]
    have d : ∀ η : ℝ, 0 < η → ∃ C : Chain, C.n = n ∧ bestS n x - η < C.d (x*C.tau) := by
      intro η he
      obtain ⟨C,hc,hd,_,_⟩ := approx η he
      exact ⟨C,hc,hd⟩
    refine ⟨chain_sup cd n x _ (fun C hc => (bd C hc).1) d,
      chain_sup cb n x _ (fun C hc => (bd C hc).2.1) ?_,
      chain_sup cs n x _ (fun C hc => (bd C hc).2.2) ?_,?_⟩
    · intro η he
      obtain ⟨C,hc,_,hb,_⟩ := approx η he
      exact ⟨C,hc,hb⟩
    · intro η he
      obtain ⟨C,hc,_,_,hs⟩ := approx η he
      exact ⟨C,hc,hs⟩
    · intro η he
      obtain ⟨C,hc,hd⟩ := d η he
      obtain ⟨D,⟨L⟩⟩ := rename C hc
      exact ⟨D,by rw [L.d,L.tau]; exact hd⟩
end Mixing
