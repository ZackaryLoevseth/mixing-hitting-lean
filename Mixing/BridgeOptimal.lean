module

public import Mixing.BridgeWitness

@[expose] public section

noncomputable section
namespace Mixing.Bridge
open SecondReading (Distance Scale TimeFactor FixedTimeFactor ThresholdFactor)

def Corresponds (f : Chain → ℝ → ℝ) (F : Distance) :=
  ∀ {n : ℕ} {C : Chain} {D : SecondReading.Chain n}, Labels C D → F n D = f C

def CorrespondsA (a : Chain → ℝ) (A : Scale) :=
  ∀ {n : ℕ} {C : Chain} {D : SecondReading.Chain n}, Labels C D → A n D = a C

theorem time {f : Chain → ℝ → ℝ} {F : Distance} {a : Chain → ℝ} {A : Scale} {ε c : ℝ}
    (hf : Corresponds f F) (ha : CorrespondsA a A)
    (h : optimal (fun _ => True) a f ε c) :
    IsLeast {b | TimeFactor F A ε b} c := by
  constructor
  · intro n D
    rw [hf (identity D), ha (identity D)]
    exact h.2.1 _ trivial
  · intro b hb
    apply h.2.2
    intro C _
    obtain ⟨D,⟨L⟩⟩ := rename C (n := C.n) rfl
    have g := hb _ D
    rw [hf L, ha L] at g
    exact g

theorem fixed {f : Chain → ℝ → ℝ} {F : Distance} {n : ℕ} {ε c : ℝ}
    (hf : Corresponds f F)
    (h : optimal (fun C => C.n = n) Chain.tau f ε c) :
    IsLeast {b | FixedTimeFactor F n ε b} c := by
  constructor
  · intro D
    rw [hf (identity D), (identity D).tau]
    exact h.2.1 _ (size D)
  · intro b hb
    apply h.2.2
    intro C hc
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    have g := hb D
    rw [hf L, L.tau] at g
    exact g

theorem afterTime {f : Chain → ℝ → ℝ} {F : Distance} {ε c : ℝ}
    (hf : Corresponds f F) (h : bestAfter f ε c) :
    IsLeast {b | ThresholdFactor F ε b} c := by
  constructor
  · intro n D t ht
    rw [hf (identity D), (identity D).tau]
    exact h.1 _ _ ht
  · intro b hb
    apply h.2
    intro C t ht
    obtain ⟨D,⟨L⟩⟩ := rename C (n := C.n) rfl
    have g := hb _ D t ht
    rw [hf L, L.tau] at g
    exact g

theorem cd : Corresponds Chain.d SecondReading.distanceD := fun L => L.d
theorem cb : Corresponds Chain.dbar SecondReading.distanceDbar := fun L => L.dbar
theorem cs : Corresponds Chain.sep SecondReading.distanceS := fun L => L.sep
theorem ct : CorrespondsA Chain.tau SecondReading.scaleTau := fun L => L.tau

theorem corHit (h : Corollary_1_8) : SecondReading.Corollary_1_8 := by
  refine ⟨?_,?_,?_⟩
  · intro ε he hc
    exact time cd (fun L => L.M) ((h ε he).1 hc)
  · intro ε he hc
    exact time cd (fun L => L.h) ((h ε he).2.1 hc)
  · intro ε he hc
    exact time cd (fun L => L.T) ((h ε he).2.2 hc)
end Mixing.Bridge
