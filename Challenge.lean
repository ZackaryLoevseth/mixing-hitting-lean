module

public import Mathlib

/-!
# Best constants between mixing times and hitting times of reversible Markov chains

The theorems of hexagonmath.org/2612.08757, for chains in continuous time, and all definitions that
they need.  The numbers are the paper's.  `Solution.lean` proves them with the library `Mixing`.

Four distances from equilibrium at time `t`: `C.d t` is the total variation distance to the
stationary law `π`, `C.dbar t` the one between two starting points, `C.sep t` the separation, and
`C.u t` the uniform distance.  Four parameters given by mean hitting times: `C.tau` is Kemeny's
constant `τ₀`, `C.M` the largest mean hitting time from a start with the law `π`, `C.h` the largest
mean hitting time, and `C.T` the largest mean commute time.  Theorems 1.1 and 1.2 and the first part
of Corollary 1.3 have an earlier public proof, by A. Vázquez Velasco, 22 December 2026.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ## Markov chains in continuous time, built from their jumps and waiting times -/
namespace Coal
section Chains
variable {S : Type*} [MeasurableSpace S]

open Classical in
/-- The transition laws `κ` as a kernel.  Lean wants every `κ s` to be a probability measure, so a
state where it isn't is never left.  This doesn't happen below. -/
noncomputable def toKernel [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S) :
    Kernel S S :=
  Kernel.ofFunOfCountable fun s => if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s
instance isMarkovKernel_toKernel [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S) :
    IsMarkovKernel (toKernel κ) := ⟨fun s => by
  classical
  change IsProbabilityMeasure (if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s)
  split_ifs with h
  exacts [h, inferInstance]⟩
/-- The law of the trajectory `ω 0, ω 1, ω 2, …` of the Markov chain in discrete time with
transition laws `κ` that starts in the state `s₀`. -/
noncomputable def chain [DiscreteMeasurableSpace S] [Countable S] (κ : S → Measure S) (s₀ : S) :
    Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) fun n =>
    (toKernel κ).comap (fun h : (i : Iic n) → S => h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)
/-- The law of the next state, with jump rates `rate s`.  It is `s` itself if their total is `0`. -/
noncomputable def jump (rate : S → Measure S) (s : S) : Measure S :=
  if rate s Set.univ = 0 then Measure.dirac s else (rate s Set.univ)⁻¹ • rate s
/-- **The Markov chain in continuous time**, started in `s₀`: the states `ω.1 0, ω.1 1, …` that it
visits, and independent exponential variables `ω.2 0, ω.2 1, …` with mean `1`. -/
noncomputable def ctmc [DiscreteMeasurableSpace S] [Countable S] (rate : S → Measure S) (s₀ : S) :
    Measure ((ℕ → S) × (ℕ → ℝ)) :=
  (chain (jump rate) s₀).prod (Measure.infinitePi fun _ => expMeasure 1)
/-- The time at which the `n`-th state is entered.  The mean time in a state is `1 / total rate`. -/
noncomputable def enter (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ range n, ENNReal.ofReal (ω.2 k) / rate (ω.1 k) Set.univ
/-- At time `t` the chain is in the state `s`. -/
def StateAt (rate : S → Measure S) (ω : (ℕ → S) × (ℕ → ℝ)) (t : ℝ≥0∞) (s : S) : Prop :=
  ∃ n, enter rate ω n ≤ t ∧ t < enter rate ω (n + 1) ∧ ω.1 n = s
/-- The first time at which the chain is in `A`; it is `∞` if there is no such time. -/
noncomputable def hit (rate : S → Measure S) (A : Set S) (ω : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  sInf {t | ∃ s ∈ A, StateAt rate ω t s}
/-- **The mean time** until the chain in continuous time, started in `s₀`, is in `A`. -/
noncomputable def meanHit [DiscreteMeasurableSpace S] [Countable S] (rate : S → Measure S)
    (A : Set S) (s₀ : S) : ℝ≥0∞ := ∫⁻ ω, hit rate A ω ∂ctmc rate s₀
end Chains

/-- **Reversible jump rates** on a finite set, with the reversible law `pi`: the chain jumps from
`x` to `y` at rate `q x y`.  A rate `q x x` has no effect. -/
structure Rev (V : Type*) [Fintype V] where
  pi : V → ℝ
  q : V → V → ℝ
  pi_pos : ∀ x, 0 < pi x
  pi_sum : ∑ x, pi x = 1
  q_nonneg : ∀ x y, 0 ≤ q x y
  rev : ∀ x y, pi x * q x y = pi y * q y x

section Walks
variable {V : Type*} [Fintype V]
/-- Every state can be reached from every other one. -/
def Rev.Irreducible (C : Rev V) : Prop := ∀ x y, Relation.ReflTransGen (fun a b => 0 < C.q a b) x y
/-- The mean of `f` under the reversible law. -/
noncomputable def Rev.E (C : Rev V) (f : V → ℝ) : ℝ := ∑ x, C.pi x * f x

variable [MeasurableSpace V]
/-- The jump rates as measures: from `x` to `y` at rate `q x y`. -/
noncomputable def walkRate (C : Rev V) (x : V) : Measure V :=
  ∑ y, ENNReal.ofReal (C.q x y) • Measure.dirac y

variable [DiscreteMeasurableSpace V]
/-- **The mean hitting time** of `y` after a start in `x`. -/
noncomputable def hitTime (C : Rev V) (x y : V) : ℝ≥0∞ := meanHit (walkRate C) {y} x
/-- **The largest commute time**: the largest mean time of a round trip between two states. -/
noncomputable def commuteTime (C : Rev V) : ℝ≥0∞ := ⨆ x, ⨆ y, hitTime C x y + hitTime C y x
/-- **Kemeny's constant**: the mean time to go from a random state to an independent random state,
both chosen from the reversible law. -/
noncomputable def kemenyTime (C : Rev V) : ℝ≥0∞ :=
  ∑ x, ∑ z, ENNReal.ofReal (C.pi x * C.pi z) * hitTime C x z
end Walks
end Coal

/-! ## The chains of the paper, their distances from equilibrium and their parameters -/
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

/-! ## The results -/
namespace MixingHitting
open Mixing

/-- `exp(tQ)` gives the law of the chain at time `t`. -/
theorem transition_law (C : Chain) (t : ℝ) (ht : 0 ≤ t) (x y : C.V) :
    C.P t x y = (Coal.ctmc (Coal.walkRate C.R) x
      {ω | Coal.StateAt (Coal.walkRate C.R) ω (ENNReal.ofReal t) y}).toReal := by sorry

/-- `τ₀ = ∑_y π(y) E_x H_y` for every state `x`. -/
theorem kemeny_identity (C : Chain) (x : C.V) : C.tau = ∑ y, C.pi y * C.H x y := by sorry

/-- **Theorem 1.1.**  Bounds for one chain, and the suprema over all chains with `n` states. -/
theorem theorem_1_1 :
    (∀ (C : Chain) (t : ℝ), 0 ≤ t →
      C.sep t ≤ spectralTail C t ∧ spectralTail C t ≤ bestS C.n (t / C.tau)) ∧
    ∀ (n : ℕ) (x : ℝ), 2 ≤ n → 0 < x →
      IsLUB {a | ∃ C : Chain, C.n = n ∧ C.d (x * C.tau) = a} (bestS n x) ∧
      IsLUB {a | ∃ C : Chain, C.n = n ∧ C.dbar (x * C.tau) = a} (bestS n x) ∧
      IsLUB {a | ∃ C : Chain, C.n = n ∧ C.sep (x * C.tau) = a} (bestS n x) := by sorry

/-- **Theorem 1.2.**  The best constants at the level `1/e`, for all chains and for `n` states. -/
theorem theorem_1_2 :
    optimal (fun _ => True) Chain.tau Chain.dbar invE (tk 4 / 4) ∧
    optimal (fun _ => True) Chain.tau Chain.sep invE (tk 4 / 4) ∧
    1.0879981719 < tk 4 / 4 ∧ tk 4 / 4 < 1.0879981720 ∧ ∀ n : ℕ, 2 ≤ n →
    let c := if n = 2 then 1 else if n = 3 then tk 2 / 2 else if n = 4 then tk 3 / 3 else tk 4 / 4
    optimal (fun C => C.n = n) Chain.tau Chain.dbar invE c ∧
    optimal (fun C => C.n = n) Chain.tau Chain.sep invE c := by sorry

/-- **Corollary 1.3.**  `C(ε)` is the smallest constant such that all three distances are at most
`ε` from the time `C(ε) τ₀` on.  It is `1` for `ε ≥ 1/2`, and `ln(1/ε)` for `ε ≤ e^(-x)` with the
positive root `x` of `e^x = 1 + 2x`. -/
theorem corollary_1_3 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    IsLUB (Set.range fun k : ℕ => gamma (k+1) ε / ((k : ℝ)+1)) (universal ε) ∧
    IsLeast {b | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → C.d t ≤ ε} (universal ε) ∧
    IsLeast {b | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → C.dbar t ≤ ε} (universal ε) ∧
    IsLeast {b | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → C.sep t ≤ ε} (universal ε) ∧
    (1/2 ≤ ε → universal ε = 1) ∧ (∃! x : ℝ, 0 < x ∧ Real.exp x = 1+2*x) ∧ ∀ x : ℝ, 0 < x →
    Real.exp x = 1+2*x → ε ≤ Real.exp (-x) → universal ε = Real.log (1/ε) := by sorry

/-- **(1.5)**  All quantities for the chains with two states. -/
theorem two_states :
    (∀ p ∈ probs, ∀ r : ℝ, 0 < r → ∃ C, Two C p r) ∧ ∀ (C : Chain) (p r : ℝ), Two C p r →
    C.tau = 1/r ∧ C.M = (1-p)/(r*p) ∧ C.h = 1/(r*p) ∧ C.T = 1/(r*p*(1-p)) ∧
    C.lam ⟨1, C.size⟩ = r ∧ ∀ t : ℝ, 0 ≤ t →
      C.d t = (1-p)*Real.exp (-r*t) ∧ C.dbar t = Real.exp (-r*t) ∧
      C.sep t = Real.exp (-r*t) ∧ C.u t = (1-p)/p * Real.exp (-r*t) := by sorry

/-- **Theorem 1.4.**  The uniform distance, for every `t > 0`. -/
theorem theorem_1_4 (C : Chain) (t : ℝ) (ht : 0 < t) :
    C.u t ≤ peak (uM t C.M) ∧ C.u t ≤ peak (uh t C.h) ∧ C.u t ≤ peak (uT t C.T) := by sorry

/-- **Theorem 1.5.**  Separation, and total variation between two starting points. -/
theorem theorem_1_5 (C : Chain) (t : ℝ) :
    (C.T / 4 ≤ t → C.sep t ≤ Real.exp (-4 * t / C.T)) ∧
    (C.T / 8 ≤ t → C.dbar t ≤ Real.exp (-4 * t / C.T)) := by sorry

/-- **Theorem 1.6.**  Total variation distance to the stationary law. -/
theorem theorem_1_6 (C : Chain) (t : ℝ) :
    (C.M / 2 ≤ t → C.d t ≤ 1/2 * Real.exp (-t / C.M)) ∧
    (ah * C.h ≤ t → C.d t ≤ peak (dh t C.h)) ∧
    (aT * C.T ≤ t → C.d t ≤ peak (dT t C.T)) := by sorry

/-- After **Theorem 1.6**: every bound in the three theorems is attained by a chain with two states,
for every value `z` of the parameter and every time `t` in the range of the bound. -/
theorem bounds_attained (z t : ℝ) (hz : 0 < z) (ht : 0 < t) :
    ((∃ C : Chain, C.n = 2 ∧ C.M = z ∧ C.u t = peak (uM t z)) ∧
     (∃ C : Chain, C.n = 2 ∧ C.h = z ∧ C.u t = peak (uh t z)) ∧
     ∃ C : Chain, C.n = 2 ∧ C.T = z ∧ C.u t = peak (uT t z)) ∧
    ((z/4 ≤ t → ∃ C : Chain, C.n = 2 ∧ C.T = z ∧ C.sep t = Real.exp (-4*t/z)) ∧
     (z/8 ≤ t → ∃ C : Chain, C.n = 2 ∧ C.T = z ∧ C.dbar t = Real.exp (-4*t/z))) ∧
    (z/2 ≤ t → ∃ C : Chain, C.n = 2 ∧ C.M = z ∧ C.d t = 1/2 * Real.exp (-t/z)) ∧
    (ah*z ≤ t → ∃ C : Chain, C.n = 2 ∧ C.h = z ∧ C.d t = peak (dh t z)) ∧
    (aT*z ≤ t → ∃ C : Chain, C.n = 2 ∧ C.T = z ∧ C.d t = peak (dT t z)) := by sorry

/-- **Theorem 1.7.**  Before those times each of these five bounds fails for some chain, `n = 3`. -/
theorem theorem_1_7 (x : ℝ) (hx : 0 < x) :
    (x < 1/4 → ∃ C : Chain, C.n = 3 ∧ Real.exp (-4*x) < C.sep (x * C.T)) ∧
    (x < 1/8 → ∃ C : Chain, C.n = 3 ∧ Real.exp (-4*x) < C.dbar (x * C.T)) ∧
    (x < 1/2 → ∃ C : Chain, C.n = 3 ∧ peak (dM x 1) < C.d (x * C.M)) ∧
    (x < ah → ∃ C : Chain, C.n = 3 ∧ peak (dh x 1) < C.d (x * C.h)) ∧
    (x < aT → ∃ C : Chain, C.n = 3 ∧ peak (dT x 1) < C.d (x * C.T)) := by sorry

/-- **Corollary 1.8.**  The best constants for the total variation mixing time at the level `ε`. -/
theorem corollary_1_8 (ε : ℝ) (hε : 0 < ε) :
    (ε ≤ 1/2 * Real.exp (-(1/2)) →
      optimal (fun _ => True) Chain.M Chain.d ε (Real.log (1/(2*ε)))) ∧
    (ε ≤ phi * Real.exp (-phi) →
      optimal (fun _ => True) Chain.h Chain.d ε (peak fun p => p * Real.log ((1-p)/ε))) ∧
    (ε ≤ (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2)⁻¹) →
      optimal (fun _ => True) Chain.T Chain.d ε (peak fun p => p*(1-p)*Real.log ((1-p)/ε))) := by
  sorry

/-- **Proposition 7.1.**  Bounds for the supremum of the separation at the time `x T`, `x < 1/4`. -/
theorem proposition_7_1 (x : ℝ) (h0 : 0 < x) (h1 : x < 1/4) :
    (∀ C : Chain, C.sep (x*C.T) ≤ 1/(4*Real.exp 1*x)) ∧
    ∀ η : ℝ, 0 < η → ∃ C : Chain,
      1/(4*Real.exp 1*x) * (1-(1-4*x)*Real.exp (-4*x/(1-4*x))) - η < C.sep (x*C.T) := by sorry

end MixingHitting
