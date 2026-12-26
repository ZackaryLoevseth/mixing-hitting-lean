module

public import Mixing.OrderedRoots

@[expose] public section

noncomputable section
namespace Mixing.Bridge

theorem um (a t : ℝ) : SecondReading.boundUM a t = peak (uM t a) := by
  unfold uM
  simp only [neg_div]
  rfl
theorem uh' (a t : ℝ) : SecondReading.boundUh a t = peak (uh t a) := by
  unfold uh
  simp only [neg_div]
  rfl
theorem ut (a t : ℝ) : SecondReading.boundUT a t = peak (uT t a) := by
  unfold uT
  simp only [neg_div]
  rfl
theorem dm (a t : ℝ) : SecondReading.boundDMEnvelope a t = peak (dM t a) := by
  unfold dM
  simp only [neg_div]
  rfl
theorem dh' (a t : ℝ) : SecondReading.boundDh a t = peak (dh t a) := by
  unfold dh
  simp only [neg_div]
  rfl
theorem dt (a t : ℝ) : SecondReading.boundDT a t = peak (dT t a) := by
  unfold dT
  simp only [neg_div]
  rfl

theorem gap (h : Lemma_5_1) : SecondReading.Lemma_5_1 := by
  intro n D
  rw [(identity D).T, (identity D).M, (identity D).h]
  obtain ⟨b,c,d,e⟩ := h (lift D)
  refine ⟨c,d,?_⟩
  intro i hi hn
  rw [eigen D i hn]
  exact ⟨b _ hi,e _ hi⟩

theorem sep (h : Theorem_1_5) : SecondReading.Theorem_1_5 := by
  constructor
  · intro n D t
    rw [(identity D).T, (identity D).sep, ← neg_div, ← neg_mul]
    exact h.1 _ _
  · intro n D t
    rw [(identity D).T, (identity D).dbar, ← neg_div, ← neg_mul]
    exact h.2 _ _

theorem uniform (h : Theorem_1_4) : SecondReading.Theorem_1_4 := by
  refine ⟨?_,?_,?_⟩
  · intro n D t ht
    rw [(identity D).M, (identity D).uniform, um]
    exact h.1 _ _ ht
  · intro n D t ht
    rw [(identity D).h, (identity D).uniform, uh']
    exact h.2.1 _ _ ht
  · intro n D t ht
    rw [(identity D).T, (identity D).uniform, ut]
    exact h.2.2 _ _ ht

theorem variation (h : Theorem_1_6) : SecondReading.Theorem_1_6 := by
  refine ⟨?_,?_,?_⟩
  · intro n D t
    rw [(identity D).d, (identity D).M, ← neg_div]
    exact (h _ _).1
  · intro n D t
    rw [(identity D).d, (identity D).h, dh']
    exact (h _ _).2.1
  · intro n D t
    rw [(identity D).d, (identity D).T, dt]
    exact (h _ _).2.2

theorem two (h : TwoStateFormula) : SecondReading.Two_state_formulas := by
  constructor
  · intro p r hp hp' hr
    let π : Fin 2 → ℝ := fun i => if i = 0 then p else 1-p
    have pos (i : Fin 2) : 0 < π i := by unfold π; split <;> linarith
    let R : Coal.Rev (Fin 2) := {
      pi := π
      q := fun _ y => r*π y
      pi_pos := pos
      pi_sum := by simp [Fin.sum_univ_two,π]
      q_nonneg := fun _ y => (mul_pos hr (pos y)).le
      rev := fun _ _ => by ring }
    exact ⟨⟨le_rfl,R,fun _ y => Relation.ReflTransGen.single (mul_pos hr (pos y))⟩,
      hp,hp',hr,rfl,rfl,rfl,rfl⟩
  · intro D p r hd
    obtain ⟨hp,hp',hr,px,py,xy,yx⟩ := hd
    have H : Two (lift D) p r := by
      refine ⟨⟨hp,hp'⟩,hr,size D,(0 : Fin 2),(1 : Fin 2),?_,px,py,?_,?_⟩
      · exact (by decide : (0:Fin 2) ≠ 1)
      · change SecondReading.generator D 0 1 = _
        simpa [SecondReading.generator] using xy
      · change SecondReading.generator D 1 0 = _
        simpa [SecondReading.generator] using yx
    rw [(identity D).tau,(identity D).M,(identity D).h,(identity D).T,eigen _ _ (by decide)]
    obtain ⟨a,b,c,d,e,f⟩ := h.2 _ _ _ H
    refine ⟨a,b,c,d,e,?_⟩
    intro t ht
    rw [(identity D).d,(identity D).dbar,(identity D).sep,(identity D).uniform, ← neg_mul]
    exact f t ht

theorem balanced {C : Chain} {D : SecondReading.Chain 2} (L : Labels C D)
    {p r : ℝ} (h : Two C p r) (hb : p = 1/2) : D.rev.pi 0 = 1/2 := by
  obtain ⟨x,y,d⟩ := Chain.pair_data h
  rw [L.mass]
  rcases d.cases (L.e 0) with e|e
  · rw [e,Chain.pi,d.px,hb]
  · rw [e,Chain.pi,d.py,hb]
    norm_num
end Mixing.Bridge
