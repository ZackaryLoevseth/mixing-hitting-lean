module

public import Coal.Definitions

/-!
# The chains of the paper, their distances from equilibrium and their parameters

These are the definitions of `Challenge.lean`, in the same order and with the same text.  The order
matters: Lean gives the small proofs inside a definition the name of the definition in which they
come up first, and `lake comparator` compares the terms with these names.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
open Matrix
namespace Mixing

/-- **A chain**: a finite set `V` of at least two states with irreducible reversible jump rates. -/
structure Chain where
  V : Type
  [fin : Fintype V] [dec : DecidableEq V]
  [meas : MeasurableSpace V] [disc : DiscreteMeasurableSpace V]
  size : 2 ≤ Fintype.card V
  R : Coal.Rev V
  irr : R.Irreducible
attribute [instance] Chain.fin Chain.dec Chain.meas Chain.disc

namespace Chain
variable (C : Chain)
abbrev n := Fintype.card C.V  -- the number of states
abbrev pi := C.R.pi  -- the stationary law
/-- The generator. -/
def Q : Matrix C.V C.V ℝ :=
  Matrix.of fun x y => C.R.q x y - if x = y then ∑ z, C.R.q x z else 0
/-- The transition probabilities `exp(tQ)`.  By `transition_law` below they are those of the chain
that `Coal.ctmc` builds. -/
def P (t : ℝ) : Matrix C.V C.V ℝ := NormedSpace.exp (t • C.Q)
/-- The symmetric matrix `D^(1/2) (-Q) D^(-1/2)`, `D = diag π`, with the eigenvalues of `-Q`. -/
def B : Matrix C.V C.V ℝ := Matrix.of fun x y =>
  -(C.pi x * C.Q x y) / (Real.sqrt (C.pi x) * Real.sqrt (C.pi y))
theorem B_hermitian : C.B.IsHermitian := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · rfl
  · simp [B, Q, h, h.symm, C.R.rev y x, mul_comm]
/-- The eigenvalues `0 = λ₁ < λ₂ ≤ … ≤ λₙ` of `-Q` with multiplicity.  Index `0` is `λ₁`. -/
def lam (i : Fin C.n) : ℝ := C.B_hermitian.eigenvalues₀ i.rev
/-- Total variation distance. -/
def tv (μ ν : C.V → ℝ) : ℝ := ⨆ A : Finset C.V, |∑ x ∈ A, μ x - ∑ x ∈ A, ν x|
def d (t : ℝ) : ℝ := ⨆ x, C.tv (C.P t x) C.pi
def sep (t : ℝ) : ℝ := ⨆ x, ⨆ y, 1 - C.P t x y / C.pi y
def dbar (t : ℝ) : ℝ := ⨆ x, ⨆ y, C.tv (C.P t x) (C.P t y)
def u (t : ℝ) : ℝ := ⨆ x, ⨆ y, |C.P t x y / C.pi y - 1|
def H (x y : C.V) : ℝ := (Coal.hitTime C.R x y).toReal  -- the mean hitting time of `y` from `x`
def Hpi (y : C.V) : ℝ := C.R.E fun x => C.H x y  -- the same from a start with the law `π`
def tau : ℝ := (Coal.kemenyTime C.R).toReal
def M : ℝ := ⨆ y, C.Hpi y
def h : ℝ := ⨆ x, ⨆ y, C.H x y
def T : ℝ := (Coal.commuteTime C.R).toReal
end Chain

/-! ## Sums of exponential variables, mixing times and the bounds -/
/-- Independent exponential variables `ω 0, ω 1, …` with mean `1`. -/
def exponentials : Measure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact Measure.infinitePi fun _ => expMeasure 1
def GammaSum (k : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ range k, ω i  -- the sum of the first `k` of them
/-- `S_k(x)`, the probability that their mean is more than `x`. -/
def S (k : ℕ) (x : ℝ) : ℝ := exponentials.real {ω | (k : ℝ) * x < GammaSum k ω}
/-- The largest of `S_1(x), …, S_{n-1}(x)`. -/
def bestS (n : ℕ) (x : ℝ) : ℝ := ⨆ k : Fin (n-1), S (k.val+1) x
/-- The probability that `∑_{j ≥ 2} E_j / λ_j` is more than `t`, with independent `E_j`. -/
def spectralTail (C : Chain) (t : ℝ) : ℝ := exponentials.real
  {ω | t < ∑ i : Fin C.n, if i.val = 0 then 0 else ω i.val / C.lam i}
/-- `γ_k(ε)`, the time that the sum of `k` exponential variables exceeds with probability `ε`. -/
def gamma (k : ℕ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ exponentials.real {ω | t < GammaSum k ω} ≤ ε}
def invE : ℝ := 1 / Real.exp 1
def tk (k : ℕ) : ℝ := gamma k invE  -- `t_k = γ_k(1/e)`
/-- `C(ε)`, the supremum of `γ_k(ε) / k` over `k ≥ 1`. -/
def universal (ε : ℝ) := ⨆ k : ℕ, gamma (k+1) ε / ((k : ℝ)+1)

def mixingSet (D : ℝ → ℝ) (ε : ℝ) := {t : ℝ | 0 ≤ t ∧ D t ≤ ε}
/-- **The mixing time**: the first time at which the distance `D` is at most `ε`. -/
def mix (D : ℝ → ℝ) (ε : ℝ) : ℝ := sInf (mixingSet D ε)
/-- **`c` is the best constant** in "mixing time ≤ `c` times the parameter `a`", for the distance
`D`, the level `ε` and the chains in `family`.  By the first part the mixing time is a minimum. -/
def optimal (family : Chain → Prop) (a : Chain → ℝ) (D : Chain → ℝ → ℝ) (ε c : ℝ) : Prop :=
  (∀ C, family C → IsLeast (mixingSet (D C) ε) (mix (D C) ε)) ∧
  IsLeast {b : ℝ | ∀ C, family C → mix (D C) ε ≤ b * a C} c

def probs : Set ℝ := Set.Ioc 0 (1/2 : ℝ)
/-- The supremum of `f p` over `0 < p ≤ 1/2`. -/
def peak (f : ℝ → ℝ) : ℝ := sSup (f '' probs)
def uM (t m p : ℝ) := (1-p)/p * Real.exp (-((1-p)*t) / (p*m))
def uh (t a p : ℝ) := (1-p)/p * Real.exp (-t / (p*a))
def uT (t b p : ℝ) := (1-p)/p * Real.exp (-t / (p*(1-p)*b))
def dM (t m p : ℝ) := (1-p) * Real.exp (-((1-p)*t) / (p*m))
def dh (t a p : ℝ) := (1-p) * Real.exp (-t / (p*a))
def dT (t b p : ℝ) := (1-p) * Real.exp (-t / (p*(1-p)*b))
def ah : ℝ := Real.sqrt 5 - 2
def aT : ℝ := (2 - Real.sqrt 2) / 4
def phi : ℝ := (Real.sqrt 5 - 1) / 2
/-- Two states of mass `p ≤ 1/2` and `1 - p`, with jump rates `r (1 - p)` and `r p`. -/
def Two (C : Chain) (p r : ℝ) : Prop :=
  p ∈ probs ∧ 0 < r ∧ C.n = 2 ∧ ∃ x y : C.V, x ≠ y ∧
    C.pi x = p ∧ C.pi y = 1 - p ∧ C.Q x y = r*(1-p) ∧ C.Q y x = r*p
end Mixing
end
