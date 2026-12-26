import Mathlib
import Coal.Finite
import Coal.Commute

/-! The statements of the paper, first translation. All time and distance bounds are real. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory Matrix
namespace Mixing

/-- A finite discrete state space and an irreducible, reversible rate system. -/
structure Chain where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  [meas : MeasurableSpace V]
  [disc : DiscreteMeasurableSpace V]
  size : 2 ≤ Fintype.card V
  R : Coal.Rev V
  irr : R.Irreducible

attribute [instance] Chain.fin Chain.dec Chain.meas Chain.disc
namespace Chain

variable (C : Chain)
abbrev n := Fintype.card C.V
abbrev pi := C.R.pi
instance : Nonempty C.V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) C.size)

def Q : Matrix C.V C.V ℝ :=
  Matrix.of fun x y => C.R.q x y - if x = y then ∑ z, C.R.q x z else 0

def P (t : ℝ) : Matrix C.V C.V ℝ := NormedSpace.exp (t • C.Q)

/-- Entrywise form of D^(1/2) (-Q) D^(-1/2), D = diag π. -/
def B : Matrix C.V C.V ℝ := Matrix.of fun x y =>
  -(C.pi x * C.Q x y) / (Real.sqrt (C.pi x) * Real.sqrt (C.pi y))

/-- Type witness required by the ordered Hermitian eigenvalue API. -/
theorem B_hermitian : C.B.IsHermitian := by
  ext x y
  simp only [B, conjTranspose_apply, of_apply, star_trivial]
  by_cases h : x = y
  · subst y
    rfl
  · simp only [Q, of_apply, if_neg h, if_neg (Ne.symm h), sub_zero, pi]
    rw [C.R.rev y x, mul_comm (Real.sqrt (C.R.pi y))]

/-- λ₁,...,λₙ in nondecreasing order with multiplicity. Index 0 is λ₁. -/
def lam (i : Fin C.n) : ℝ := C.B_hermitian.eigenvalues₀ i.rev

def tv (μ ν : C.V → ℝ) : ℝ := ⨆ A : Finset C.V, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x|
def d (t : ℝ) : ℝ := ⨆ x, C.tv (C.P t x) C.pi
def sep (t : ℝ) : ℝ := ⨆ x, ⨆ y, 1 - C.P t x y / C.pi y
def dbar (t : ℝ) : ℝ := ⨆ x, ⨆ y, C.tv (C.P t x) (C.P t y)
def u (t : ℝ) : ℝ := ⨆ x, ⨆ y, |C.P t x y / C.pi y - 1|

def H (x y : C.V) : ℝ := (Coal.hitTime C.R x y).toReal
def Hpi (y : C.V) : ℝ := C.R.E fun x => C.H x y
def tau : ℝ := (Coal.kemenyTime C.R).toReal
def M : ℝ := ⨆ y, C.Hpi y
def h : ℝ := ⨆ x, ⨆ y, C.H x y
def T : ℝ := (Coal.commuteTime C.R).toReal

end Chain

def KemenyIdentity : Prop :=
  ∀ (C : Chain) (x : C.V), C.tau = ∑ y, C.pi y * C.H x y

def exponentials : Measure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact Measure.infinitePi fun _ => expMeasure 1

def GammaSum (k : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ range k, ω i
def S (k : ℕ) (x : ℝ) : ℝ := exponentials.real {ω | (k : ℝ) * x < GammaSum k ω}
def ErlangFormula : Prop := ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 ≤ x →
  S k x = Real.exp (-(k * x)) * ∑ j ∈ range k, (k * x) ^ j / (j.factorial : ℝ)

def gamma (k : ℕ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ exponentials.real {ω | t < GammaSum k ω} ≤ ε}
def invE : ℝ := 1 / Real.exp 1
def tk (k : ℕ) : ℝ := gamma k invE
def GammaSpec : Prop := ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
  0 < gamma k ε ∧ exponentials.real {ω | gamma k ε < GammaSum k ω} = ε

def Lemma_5_1 : Prop := ∀ C : Chain,
  (∀ i : Fin C.n, 0 < i.val → 4 / C.T ≤ C.lam i) ∧ C.T ≤ 2 * C.h ∧ C.T ≤ 4 * C.M ∧
  (∀ i : Fin C.n, 0 < i.val → 2 / C.h ≤ C.lam i ∧ 1 / C.M ≤ C.lam i)

def SeparationBound : Prop := ∀ (C : Chain) (t : ℝ), C.T / 4 ≤ t →
  C.sep t ≤ Real.exp (-4 * t / C.T)
def DbarBound : Prop := ∀ (C : Chain) (t : ℝ), C.T / 8 ≤ t →
  C.dbar t ≤ Real.exp (-4 * t / C.T)
def Theorem_1_5 : Prop := SeparationBound ∧ DbarBound

def probs : Set ℝ := Set.Ioc 0 (1/2 : ℝ)
def peak (f : ℝ → ℝ) : ℝ := sSup (f '' probs)
def uM (t m p : ℝ) := (1-p)/p * Real.exp (-((1-p)*t) / (p*m))
def uh (t a p : ℝ) := (1-p)/p * Real.exp (-t / (p*a))
def uT (t b p : ℝ) := (1-p)/p * Real.exp (-t / (p*(1-p)*b))
def dM (t m p : ℝ) := (1-p) * Real.exp (-((1-p)*t) / (p*m))
def dh (t a p : ℝ) := (1-p) * Real.exp (-t / (p*a))
def dT (t b p : ℝ) := (1-p) * Real.exp (-t / (p*(1-p)*b))

def UniformM : Prop := ∀ (C : Chain) (t : ℝ), 0 < t → C.u t ≤ peak (uM t C.M)
def UniformH : Prop := ∀ (C : Chain) (t : ℝ), 0 < t → C.u t ≤ peak (uh t C.h)
def UniformT : Prop := ∀ (C : Chain) (t : ℝ), 0 < t → C.u t ≤ peak (uT t C.T)
def Theorem_1_4 : Prop := UniformM ∧ UniformH ∧ UniformT

def ah : ℝ := Real.sqrt 5 - 2
def aT : ℝ := (2 - Real.sqrt 2) / 4
def Theorem_1_6 : Prop := ∀ (C : Chain) (t : ℝ),
  (C.M / 2 ≤ t → C.d t ≤ 1/2 * Real.exp (-t / C.M)) ∧
  (ah * C.h ≤ t → C.d t ≤ peak (dh t C.h)) ∧
  (aT * C.T ≤ t → C.d t ≤ peak (dT t C.T))

def Two (C : Chain) (p r : ℝ) : Prop :=
  p ∈ probs ∧ 0 < r ∧ C.n = 2 ∧ ∃ x y : C.V, x ≠ y ∧
    C.pi x = p ∧ C.pi y = 1 - p ∧ C.Q x y = r*(1-p) ∧ C.Q y x = r*p

def TwoStateFormula : Prop :=
  (∀ p ∈ probs, ∀ r : ℝ, 0 < r → ∃ C, Two C p r) ∧
  ∀ (C : Chain) (p r : ℝ), Two C p r →
  C.tau = 1/r ∧ C.M = (1-p)/(r*p) ∧ C.h = 1/(r*p) ∧ C.T = 1/(r*p*(1-p)) ∧
  C.lam ⟨1, C.size⟩ = r ∧ ∀ t : ℝ, 0 ≤ t →
    C.d t = (1-p)*Real.exp (-r*t) ∧ C.dbar t = Real.exp (-r*t) ∧
    C.sep t = Real.exp (-r*t) ∧ C.u t = (1-p)/p * Real.exp (-r*t)

def sharpTwo (a : Chain → ℝ) (D : Chain → ℝ → ℝ) (b : ℝ → ℝ → ℝ)
    (valid : ℝ → ℝ → Prop) (balanced : Prop) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ t, valid z t →
    ∃ (C : Chain) (p r : ℝ), Two C p r ∧ (balanced → p = 1/2) ∧ a C = z ∧ D C t = b t z

def EqualityTwo : Prop :=
  sharpTwo Chain.M Chain.u (fun t z => peak (uM t z)) (fun _ t => 0 < t) False ∧
  sharpTwo Chain.h Chain.u (fun t z => peak (uh t z)) (fun _ t => 0 < t) False ∧
  sharpTwo Chain.T Chain.u (fun t z => peak (uT t z)) (fun _ t => 0 < t) False ∧
  sharpTwo Chain.T Chain.sep (fun t z => Real.exp (-4*t/z)) (fun z t => z/4 ≤ t) True ∧
  sharpTwo Chain.T Chain.dbar (fun t z => Real.exp (-4*t/z)) (fun z t => z/8 ≤ t) True ∧
  sharpTwo Chain.M Chain.d (fun t z => 1/2 * Real.exp (-t/z)) (fun z t => z/2 ≤ t) True ∧
  sharpTwo Chain.h Chain.d (fun t z => peak (dh t z)) (fun z t => ah*z ≤ t) False ∧
  sharpTwo Chain.T Chain.d (fun t z => peak (dT t z)) (fun z t => aT*z ≤ t) False

def Three (a : Chain → ℝ) (D : Chain → ℝ → ℝ) (b : ℝ → ℝ) (cut : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < cut → ∃ C : Chain, C.n = 3 ∧ b x < D C (x*a C)
def Theorem_1_7 : Prop :=
  Three Chain.T Chain.sep (fun x => Real.exp (-4*x)) (1/4) ∧
  Three Chain.T Chain.dbar (fun x => Real.exp (-4*x)) (1/8) ∧
  Three Chain.M Chain.d (fun x => peak (dM x 1)) (1/2) ∧
  Three Chain.h Chain.d (fun x => peak (dh x 1)) ah ∧
  Three Chain.T Chain.d (fun x => peak (dT x 1)) aT

def mixingSet (D : ℝ → ℝ) (ε : ℝ) := {t : ℝ | 0 ≤ t ∧ D t ≤ ε}
def mix (D : ℝ → ℝ) (ε : ℝ) : ℝ := sInf (mixingSet D ε)
def tau₁ (C : Chain) := mix C.dbar invE

/-- The minimum exists, the inequality holds, and the constant is least. -/
def optimal (family : Chain → Prop) (a : Chain → ℝ) (D : Chain → ℝ → ℝ) (ε c : ℝ) : Prop :=
  (∀ C, family C → IsLeast (mixingSet (D C) ε) (mix (D C) ε)) ∧
  IsLeast {b : ℝ | ∀ C, family C → mix (D C) ε ≤ b * a C} c

def phi : ℝ := (Real.sqrt 5 - 1) / 2
def Corollary_1_8 : Prop := ∀ ε : ℝ, 0 < ε →
  (ε ≤ 1/2 * Real.exp (-(1/2)) →
    optimal (fun _ => True) Chain.M Chain.d ε (Real.log (1/(2*ε)))) ∧
  (ε ≤ phi * Real.exp (-phi) →
    optimal (fun _ => True) Chain.h Chain.d ε (peak fun p => p * Real.log ((1-p)/ε))) ∧
  (ε ≤ (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2)⁻¹) →
    optimal (fun _ => True) Chain.T Chain.d ε (peak fun p => p*(1-p)*Real.log ((1-p)/ε)))

def Proposition_7_1 : Prop := ∀ x : ℝ, 0 < x → x < 1/4 →
  (∀ C : Chain, C.sep (x*C.T) ≤ 1/(4*Real.exp 1*x)) ∧
  ∀ η : ℝ, 0 < η → ∃ C : Chain,
    1/(4*Real.exp 1*x) * (1-(1-4*x)*Real.exp (-4*x/(1-4*x))) - η < C.sep (x*C.T)

def spectralTail (C : Chain) (t : ℝ) : ℝ := exponentials.real
  {ω | t < ∑ i : Fin C.n, if i.val = 0 then 0 else ω i.val / C.lam i}
def bestS (n : ℕ) (x : ℝ) : ℝ := ⨆ k : Fin (n-1), S (k.val+1) x

def Theorem_1_1 : Prop :=
  (∀ (C : Chain) (t : ℝ), 0 ≤ t →
    C.sep t ≤ spectralTail C t ∧ spectralTail C t ≤ bestS C.n (t / C.tau)) ∧
  ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 0 < x →
    (∀ C : Chain, C.n = n →
      C.d (x*C.tau) ≤ bestS n x ∧ C.dbar (x*C.tau) ≤ bestS n x ∧
      C.sep (x*C.tau) ≤ bestS n x) ∧
    ∀ η : ℝ, 0 < η → ∃ C : Chain, C.n = n ∧ bestS n x - η < C.d (x*C.tau) ∧
      bestS n x - η < C.dbar (x*C.tau) ∧ bestS n x - η < C.sep (x*C.tau)

def bothOptimal (family : Chain → Prop) (c : ℝ) : Prop :=
  optimal family Chain.tau Chain.dbar invE c ∧ optimal family Chain.tau Chain.sep invE c
def fixedN (n : ℕ) : ℝ :=
  if n = 2 then 1 else if n = 3 then tk 2 / 2 else if n = 4 then tk 3 / 3 else tk 4 / 4
def Theorem_1_2 : Prop :=
  bothOptimal (fun _ => True) (tk 4 / 4) ∧
  1.0879981719 < tk 4 / 4 ∧ tk 4 / 4 < 1.0879981720 ∧
  ∀ n : ℕ, 2 ≤ n → bothOptimal (fun C => C.n = n) (fixedN n)

def universal (ε : ℝ) := ⨆ k : ℕ, gamma (k+1) ε / ((k : ℝ)+1)
def bestAfter (D : Chain → ℝ → ℝ) (ε c : ℝ) : Prop :=
  IsLeast {b : ℝ | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → D C t ≤ ε} c

def Corollary_1_3 : Prop :=
  (∃! x : ℝ, 0 < x ∧ Real.exp x = 1+2*x) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    IsLUB (Set.range fun k : ℕ => gamma (k+1) ε / ((k : ℝ)+1)) (universal ε) ∧
    bestAfter Chain.d ε (universal ε) ∧ bestAfter Chain.dbar ε (universal ε) ∧
    bestAfter Chain.sep ε (universal ε) ∧ (1/2 ≤ ε → universal ε = 1) ∧
    ∀ x : ℝ, 0 < x → Real.exp x = 1+2*x → ε ≤ Real.exp (-x) → universal ε = Real.log (1/ε)

end Mixing
