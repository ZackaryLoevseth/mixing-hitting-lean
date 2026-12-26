module

public import Coal.Finite
public import Coal.Voter

/-!
The statements of the paper, second translation, written independently of the first.
Indices of eigenvalues are zero-based: `eigenvalue C 1` is the paper's lambda_2.
All hitting parameters use the actual process in Coal, not first-step solutions.
`Agree.lean` proves that the first translation implies this one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

noncomputable section
namespace SecondReading

/-- All chains in this file have at least two states and are irreducible and reversible. -/
structure Chain (n : ℕ) where
  card_ge_two : 2 ≤ n
  rev : Coal.Rev (Fin n)
  irreducible : rev.Irreducible

/-- The diagonal ignores self-jumps, as in Coal.Rev.L. -/
def generator {n : ℕ} (C : Chain n) : Matrix (Fin n) (Fin n) ℝ :=
  fun x y => C.rev.q x y - if x = y then ∑ z, C.rev.q x z else 0

/-- The matrix exponential specified in the source, not a proposed spectral formula. -/
def transition {n : ℕ} (C : Chain n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • generator C)

/-- Real roots, with algebraic multiplicity, of the characteristic polynomial of -Q. -/
def orderedEigenvalues {n : ℕ} (C : Chain n) : List ℝ :=
  (Matrix.charpoly (-generator C)).roots.sort (· ≤ ·)

/-- Only indices below n occur in the paper statements. Spectrum_spec records completeness. -/
def eigenvalue {n : ℕ} (C : Chain n) (j : ℕ) : ℝ :=
  (orderedEigenvalues C).getD j 0

/-- A finite maximum, expressed using the real supremum. -/
def maxRange {α : Type} (f : α → ℝ) : ℝ := sSup (Set.range f)

/-- Total variation as the maximum over subsets, as in the paper. -/
def tv {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  maxRange fun A : Finset (Fin n) => |∑ x ∈ A, (μ x - ν x)|

def d {n : ℕ} (C : Chain n) (t : ℝ) : ℝ :=
  maxRange fun x : Fin n => tv (transition C t x) C.rev.pi

def separation {n : ℕ} (C : Chain n) (t : ℝ) : ℝ :=
  maxRange fun xy : Fin n × Fin n => 1 - transition C t xy.1 xy.2 / C.rev.pi xy.2

def dbar {n : ℕ} (C : Chain n) (t : ℝ) : ℝ :=
  maxRange fun xy : Fin n × Fin n => tv (transition C t xy.1) (transition C t xy.2)

def uniformDistance {n : ℕ} (C : Chain n) (t : ℝ) : ℝ :=
  maxRange fun xy : Fin n × Fin n => |transition C t xy.1 xy.2 / C.rev.pi xy.2 - 1|

/-- E_x H_y, using the integral of the actual first-entry time. -/
def H {n : ℕ} (C : Chain n) (x y : Fin n) : ℝ :=
  (Coal.hitTime C.rev x y).toReal

def stationaryH {n : ℕ} (C : Chain n) (y : Fin n) : ℝ :=
  ∑ x, C.rev.pi x * H C x y

def tau0 {n : ℕ} (C : Chain n) : ℝ := (Coal.kemenyTime C.rev).toReal

def M {n : ℕ} (C : Chain n) : ℝ := maxRange (stationaryH C)

def h {n : ℕ} (C : Chain n) : ℝ :=
  maxRange fun xy : Fin n × Fin n => H C xy.1 xy.2

/-- The existing process-based largest commute time, converted to a real number. -/
def T {n : ℕ} (C : Chain n) : ℝ := (Coal.commuteTime C.rev).toReal

/-- Independent, mean-one exponential random variables on a finite product space. -/
def independentExponentials (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => expMeasure 1

def gammaSum (k : ℕ) (ω : Fin k → ℝ) : ℝ := ∑ i, ω i

def gammaTail (k : ℕ) (y : ℝ) : ℝ :=
  (independentExponentials k {ω | y < gammaSum k ω}).toReal

def S (k : ℕ) (x : ℝ) : ℝ := gammaTail k ((k : ℝ) * x)

/-- Quantile of the actual sum distribution; Gamma_quantile_spec states its exact meaning. -/
def gammaQuantile (k : ℕ) (ε : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ gammaTail k y ≤ ε}

def tGamma (k : ℕ) : ℝ := gammaQuantile k (Real.exp (-1))

def spectralTail {n : ℕ} (C : Chain n) (t : ℝ) : ℝ :=
  (independentExponentials (n - 1)
    {ω | t < ∑ i : Fin (n - 1), ω i / eigenvalue C (i.val + 1)}).toReal

def maxS (n : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun k : ℕ => S k x) '' {k | 1 ≤ k ∧ k ≤ n - 1})

/-- The source's p-range excludes zero and includes one half. -/
def halfSup (f : ℝ → ℝ) : ℝ := sSup (f '' Set.Ioc (0 : ℝ) (1 / 2))

def boundUM (a t : ℝ) : ℝ :=
  halfSup fun p => (1 - p) / p * Real.exp (-((1 - p) * t / (p * a)))

def boundUh (a t : ℝ) : ℝ :=
  halfSup fun p => (1 - p) / p * Real.exp (-(t / (p * a)))

def boundUT (a t : ℝ) : ℝ :=
  halfSup fun p => (1 - p) / p * Real.exp (-(t / (p * (1 - p) * a)))

def boundDMEnvelope (a t : ℝ) : ℝ :=
  halfSup fun p => (1 - p) * Real.exp (-((1 - p) * t / (p * a)))

def boundDh (a t : ℝ) : ℝ :=
  halfSup fun p => (1 - p) * Real.exp (-(t / (p * a)))

def boundDT (a t : ℝ) : ℝ :=
  halfSup fun p => (1 - p) * Real.exp (-(t / (p * (1 - p) * a)))

def mixTime (f : ℝ → ℝ) (ε : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ f t ≤ ε}

def tau1 {n : ℕ} (C : Chain n) : ℝ := mixTime (dbar C) (Real.exp (-1))

abbrev Distance := (n : ℕ) → Chain n → ℝ → ℝ
abbrev Scale := (n : ℕ) → Chain n → ℝ

def distanceD : Distance := fun _ C => d C
def distanceDbar : Distance := fun _ C => dbar C
def distanceS : Distance := fun _ C => separation C
def scaleTau : Scale := fun _ C => tau0 C
def scaleM : Scale := fun _ C => M C
def scaleh : Scale := fun _ C => h C
def scaleT : Scale := fun _ C => T C

def TimeFactor (D : Distance) (A : Scale) (ε c : ℝ) : Prop :=
  ∀ n (C : Chain n), mixTime (D n C) ε ≤ c * A n C

def FixedTimeFactor (D : Distance) (n : ℕ) (ε c : ℝ) : Prop :=
  ∀ C : Chain n, mixTime (D n C) ε ≤ c * tau0 C

def ThresholdFactor (D : Distance) (ε c : ℝ) : Prop :=
  ∀ n (C : Chain n) (t : ℝ), 0 ≤ t → c * tau0 C ≤ t → D n C t ≤ ε

def chainSupAtTau (D : Distance) (n : ℕ) (x : ℝ) : ℝ :=
  maxRange fun C : Chain n => D n C (x * tau0 C)

def allChainSepAtCommute (x : ℝ) : ℝ :=
  maxRange fun C : Σ n : ℕ, Chain n => separation C.2 (x * T C.2)

def optimalFixedConstant (n : ℕ) : ℝ :=
  if n = 2 then 1 else if n = 3 then tGamma 2 / 2
  else if n = 4 then tGamma 3 / 3 else tGamma 4 / 4

def Cepsilon (ε : ℝ) : ℝ :=
  sSup ((fun k : ℕ => gammaQuantile k ε / (k : ℝ)) '' Set.Ici 1)

def xOne : ℝ := sInf {x : ℝ | 0 < x ∧ Real.exp x = 1 + 2 * x}

def phi : ℝ := (Real.sqrt 5 - 1) / 2

def factorh (ε : ℝ) : ℝ := halfSup fun p => p * Real.log ((1 - p) / ε)
def factorT (ε : ℝ) : ℝ := halfSup fun p => p * (1 - p) * Real.log ((1 - p) / ε)

/-- The named two-state family, with arbitrary irrelevant self-jump rates permitted. -/
def TwoStateRates (C : Chain 2) (p lam : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 / 2 ∧ 0 < lam ∧
  C.rev.pi 0 = p ∧ C.rev.pi 1 = 1 - p ∧
  C.rev.q 0 1 = lam * (1 - p) ∧ C.rev.q 1 0 = lam * p

/-! Explicit definitional obligations, not assumptions of any paper theorem. -/

def Spectrum_spec : Prop :=
  ∀ n (C : Chain n), (orderedEigenvalues C).length = n ∧ eigenvalue C 0 = 0 ∧
    Monotone (fun j : Fin n => eigenvalue C j.val) ∧
    ∀ j : ℕ, 1 ≤ j → j < n → 0 < eigenvalue C j

def Hitting_finite : Prop :=
  ∀ n (C : Chain n) (x y : Fin n), Coal.hitTime C.rev x y ≠ ⊤

def Kemeny_independent : Prop :=
  ∀ n (C : Chain n) (x : Fin n), tau0 C = ∑ y, C.rev.pi y * H C x y

def Commute_real_max : Prop :=
  ∀ n (C : Chain n), T C = maxRange fun xy : Fin n × Fin n => H C xy.1 xy.2 + H C xy.2 xy.1

def Semigroup_process_law : Prop :=
  ∀ n (C : Chain n) (t : ℝ), 0 ≤ t → ∀ x y : Fin n,
    transition C t x y =
      (Coal.ctmc (Coal.walkRate C.rev) x
        {ω | Coal.StateAt (Coal.walkRate C.rev) ω (ENNReal.ofReal t) y}).toReal

def Erlang_tail_formula : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 ≤ x →
    S k x = Real.exp (-((k : ℝ) * x)) *
      ∑ j ∈ Finset.range k, ((k : ℝ) * x) ^ j / (Nat.factorial j : ℝ)

def Gamma_quantile_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    0 < gammaQuantile k ε ∧ gammaTail k (gammaQuantile k ε) = ε ∧
      ∀ y : ℝ, 0 < y → gammaTail k y = ε → y = gammaQuantile k ε

def Positive_root_spec : Prop :=
  0 < xOne ∧ Real.exp xOne = 1 + 2 * xOne ∧
    ∀ x : ℝ, 0 < x → Real.exp x = 1 + 2 * x → x = xOne

def Mixing_times_attained : Prop :=
  ∀ n (C : Chain n) (ε : ℝ), 0 < ε → ε < 1 →
    ∀ D : Distance, D = distanceD ∨ D = distanceDbar ∨ D = distanceS →
      IsLeast {t : ℝ | 0 ≤ t ∧ D n C t ≤ ε} (mixTime (D n C) ε)

/-! Paper statements. No theorem proof is included in this file. -/

/-- Separately named clauses allow partial progress without weakening Lemma 5.1. -/
def Lemma_5_1_commute_h : Prop := ∀ n (C : Chain n), T C ≤ 2 * h C

def Lemma_5_1_commute_M : Prop := ∀ n (C : Chain n), T C ≤ 4 * M C

def Lemma_5_1_eigenvalue_T : Prop :=
  ∀ n (C : Chain n) (j : ℕ), 1 ≤ j → j < n → 4 / T C ≤ eigenvalue C j

def Lemma_5_1_eigenvalue_h : Prop :=
  ∀ n (C : Chain n) (j : ℕ), 1 ≤ j → j < n → 2 / h C ≤ eigenvalue C j

def Lemma_5_1_eigenvalue_M : Prop :=
  ∀ n (C : Chain n) (j : ℕ), 1 ≤ j → j < n → 1 / M C ≤ eigenvalue C j

def Lemma_5_1 : Prop :=
  ∀ n (C : Chain n), T C ≤ 2 * h C ∧ T C ≤ 4 * M C ∧
    ∀ j : ℕ, 1 ≤ j → j < n →
      4 / T C ≤ eigenvalue C j ∧ 2 / h C ≤ eigenvalue C j ∧ 1 / M C ≤ eigenvalue C j

def Theorem_1_5_separation : Prop :=
  ∀ n (C : Chain n) (t : ℝ), T C / 4 ≤ t → separation C t ≤ Real.exp (-(4 * t / T C))

def Theorem_1_5_dbar : Prop :=
  ∀ n (C : Chain n) (t : ℝ), T C / 8 ≤ t → dbar C t ≤ Real.exp (-(4 * t / T C))

def Theorem_1_5 : Prop := Theorem_1_5_separation ∧ Theorem_1_5_dbar

def Theorem_1_4_M : Prop :=
  ∀ n (C : Chain n) (t : ℝ), 0 < t → uniformDistance C t ≤ boundUM (M C) t

def Theorem_1_4_h : Prop :=
  ∀ n (C : Chain n) (t : ℝ), 0 < t → uniformDistance C t ≤ boundUh (h C) t

def Theorem_1_4_T : Prop :=
  ∀ n (C : Chain n) (t : ℝ), 0 < t → uniformDistance C t ≤ boundUT (T C) t

def Theorem_1_4 : Prop := Theorem_1_4_M ∧ Theorem_1_4_h ∧ Theorem_1_4_T

def Theorem_1_6 : Prop :=
  (∀ n (C : Chain n) (t : ℝ), M C / 2 ≤ t → d C t ≤ (1 / 2) * Real.exp (-(t / M C))) ∧
  (∀ n (C : Chain n) (t : ℝ), (Real.sqrt 5 - 2) * h C ≤ t → d C t ≤ boundDh (h C) t) ∧
  (∀ n (C : Chain n) (t : ℝ), (2 - Real.sqrt 2) / 4 * T C ≤ t → d C t ≤ boundDT (T C) t)

def Two_state_formulas : Prop :=
  (∀ p lam : ℝ, 0 < p → p ≤ 1 / 2 → 0 < lam → ∃ C : Chain 2, TwoStateRates C p lam) ∧
  (∀ (C : Chain 2) (p lam : ℝ), TwoStateRates C p lam →
    tau0 C = 1 / lam ∧ M C = (1 - p) / (lam * p) ∧ h C = 1 / (lam * p) ∧
    T C = 1 / (lam * p * (1 - p)) ∧ eigenvalue C 1 = lam ∧
    ∀ t : ℝ, 0 ≤ t →
      d C t = (1 - p) * Real.exp (-(lam * t)) ∧
      dbar C t = Real.exp (-(lam * t)) ∧ separation C t = Real.exp (-(lam * t)) ∧
      uniformDistance C t = (1 - p) / p * Real.exp (-(lam * t)))

def Equality_two_states : Prop :=
  (∀ a t : ℝ, 0 < a → 0 < t → ∃ C : Chain 2, M C = a ∧ uniformDistance C t = boundUM a t) ∧
  (∀ a t : ℝ, 0 < a → 0 < t → ∃ C : Chain 2, h C = a ∧ uniformDistance C t = boundUh a t) ∧
  (∀ a t : ℝ, 0 < a → 0 < t → ∃ C : Chain 2, T C = a ∧ uniformDistance C t = boundUT a t) ∧
  (∀ a t : ℝ, 0 < a → a / 4 ≤ t → ∃ C : Chain 2,
    C.rev.pi 0 = 1 / 2 ∧ T C = a ∧ separation C t = Real.exp (-(4 * t / a))) ∧
  (∀ a t : ℝ, 0 < a → a / 8 ≤ t → ∃ C : Chain 2,
    C.rev.pi 0 = 1 / 2 ∧ T C = a ∧ dbar C t = Real.exp (-(4 * t / a))) ∧
  (∀ a t : ℝ, 0 < a → a / 2 ≤ t → ∃ C : Chain 2,
    C.rev.pi 0 = 1 / 2 ∧ M C = a ∧ d C t = (1 / 2) * Real.exp (-(t / a))) ∧
  (∀ a t : ℝ, 0 < a → (Real.sqrt 5 - 2) * a ≤ t →
    ∃ C : Chain 2, h C = a ∧ d C t = boundDh a t) ∧
  (∀ a t : ℝ, 0 < a → (2 - Real.sqrt 2) / 4 * a ≤ t →
    ∃ C : Chain 2, T C = a ∧ d C t = boundDT a t)

def Theorem_1_7 : Prop :=
  (∀ x : ℝ, 0 < x → x < 1 / 4 → ∃ C : Chain 3,
    Real.exp (-(4 * x)) < separation C (x * T C)) ∧
  (∀ x : ℝ, 0 < x → x < 1 / 8 → ∃ C : Chain 3,
    Real.exp (-(4 * x)) < dbar C (x * T C)) ∧
  (∀ x : ℝ, 0 < x → x < 1 / 2 → ∃ C : Chain 3,
    boundDMEnvelope 1 x < d C (x * M C)) ∧
  (∀ x : ℝ, 0 < x → x < Real.sqrt 5 - 2 → ∃ C : Chain 3,
    boundDh 1 x < d C (x * h C)) ∧
  (∀ x : ℝ, 0 < x → x < (2 - Real.sqrt 2) / 4 → ∃ C : Chain 3,
    boundDT 1 x < d C (x * T C))

def Corollary_1_8 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε ≤ (1 / 2) * Real.exp (-(1 / 2)) →
    IsLeast {c : ℝ | TimeFactor distanceD scaleM ε c} (Real.log (1 / (2 * ε)))) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ phi * Real.exp (-phi) →
    IsLeast {c : ℝ | TimeFactor distanceD scaleh ε c} (factorh ε)) ∧
  (∀ ε : ℝ, 0 < ε → ε ≤ (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2)⁻¹) →
    IsLeast {c : ℝ | TimeFactor distanceD scaleT ε c} (factorT ε))

def Proposition_7_1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 / 4 →
    (1 / (4 * Real.exp 1 * x)) *
      (1 - (1 - 4 * x) * Real.exp (-(4 * x / (1 - 4 * x)))) ≤ allChainSepAtCommute x ∧
    allChainSepAtCommute x ≤ 1 / (4 * Real.exp 1 * x)

def Theorem_1_1 : Prop :=
  (∀ n (C : Chain n) (t : ℝ), 0 ≤ t →
    separation C t ≤ spectralTail C t ∧ spectralTail C t ≤ maxS n (t / tau0 C)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 0 < x →
    chainSupAtTau distanceD n x = maxS n x ∧
    chainSupAtTau distanceDbar n x = maxS n x ∧
    chainSupAtTau distanceS n x = maxS n x ∧
    ∀ η : ℝ, 0 < η → ∃ C : Chain n, maxS n x - η < d C (x * tau0 C))

def Theorem_1_2 : Prop :=
  IsLeast {c : ℝ | TimeFactor distanceDbar scaleTau (Real.exp (-1)) c} (tGamma 4 / 4) ∧
  (10879981719 : ℝ) / 10000000000 < tGamma 4 / 4 ∧
  tGamma 4 / 4 < (10879981720 : ℝ) / 10000000000 ∧
  IsLeast {c : ℝ | TimeFactor distanceS scaleTau (Real.exp (-1)) c} (tGamma 4 / 4) ∧
  ∀ n : ℕ, 2 ≤ n →
    IsLeast {c : ℝ | FixedTimeFactor distanceDbar n (Real.exp (-1)) c} (optimalFixedConstant n) ∧
    IsLeast {c : ℝ | FixedTimeFactor distanceS n (Real.exp (-1)) c} (optimalFixedConstant n)

def Corollary_1_3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    IsLeast {c : ℝ | ThresholdFactor distanceD ε c} (Cepsilon ε) ∧
    IsLeast {c : ℝ | ThresholdFactor distanceDbar ε c} (Cepsilon ε) ∧
    IsLeast {c : ℝ | ThresholdFactor distanceS ε c} (Cepsilon ε) ∧
    (1 / 2 ≤ ε → Cepsilon ε = 1) ∧
    (ε ≤ Real.exp (-xOne) → Cepsilon ε = Real.log (1 / ε))

end SecondReading
