module

public import Mixing

/-!
# The proofs of the statements in `Challenge.lean`

The statements are the same.  The proofs come from the library `Mixing`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MixingHitting
open Mixing

/-- `exp(tQ)` gives the law of the chain at time `t`. -/
theorem transition_law (C : Chain) (t : ℝ) (ht : 0 ≤ t) (x y : C.V) :
    C.P t x y = (Coal.ctmc (Coal.walkRate C.R) x
      {ω | Coal.StateAt (Coal.walkRate C.R) ω (ENNReal.ofReal t) y}).toReal :=
  Mixing.semigroup_process_law C t ht x y

/-- `τ₀ = ∑_y π(y) E_x H_y` for every state `x`. -/
theorem kemeny_identity (C : Chain) (x : C.V) : C.tau = ∑ y, C.pi y * C.H x y :=
  Mixing.kemeny_identity C x

/-- A number is the supremum of `F` over a family if it is a bound and `F` comes close to it. -/
theorem isLUB_of_close {ι : Type*} {q : ι → Prop} {F : ι → ℝ} {s : ℝ} (up : ∀ i, q i → F i ≤ s)
    (close : ∀ η : ℝ, 0 < η → ∃ i, q i ∧ s - η < F i) : IsLUB {a | ∃ i, q i ∧ F i = a} s := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact up i hi
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨i, hi, h⟩ := close η hη
    have := hb ⟨i, hi, rfl⟩
    linarith

/-- **Theorem 1.1.**  Bounds for one chain, and the suprema over all chains with `n` states. -/
theorem theorem_1_1 :
    (∀ (C : Chain) (t : ℝ), 0 ≤ t →
      C.sep t ≤ spectralTail C t ∧ spectralTail C t ≤ bestS C.n (t / C.tau)) ∧
    ∀ (n : ℕ) (x : ℝ), 2 ≤ n → 0 < x →
      IsLUB {a | ∃ C : Chain, C.n = n ∧ C.d (x * C.tau) = a} (bestS n x) ∧
      IsLUB {a | ∃ C : Chain, C.n = n ∧ C.dbar (x * C.tau) = a} (bestS n x) ∧
      IsLUB {a | ∃ C : Chain, C.n = n ∧ C.sep (x * C.tau) = a} (bestS n x) := by
  refine ⟨Mixing.theorem_1_1.1, fun n x hn hx => ?_⟩
  obtain ⟨up, close⟩ := Mixing.theorem_1_1.2 n hn x hx
  refine ⟨isLUB_of_close (fun C h => (up C h).1) fun η hη => ?_,
    isLUB_of_close (fun C h => (up C h).2.1) fun η hη => ?_,
    isLUB_of_close (fun C h => (up C h).2.2) fun η hη => ?_⟩ <;>
  obtain ⟨C, h, h1, h2, h3⟩ := close η hη
  exacts [⟨C, h, h1⟩, ⟨C, h, h2⟩, ⟨C, h, h3⟩]

/-- **Theorem 1.2.**  The best constants at the level `1/e`, for all chains and for `n` states. -/
theorem theorem_1_2 :
    optimal (fun _ => True) Chain.tau Chain.dbar invE (tk 4 / 4) ∧
    optimal (fun _ => True) Chain.tau Chain.sep invE (tk 4 / 4) ∧
    1.0879981719 < tk 4 / 4 ∧ tk 4 / 4 < 1.0879981720 ∧ ∀ n : ℕ, 2 ≤ n →
    let c := if n = 2 then 1 else if n = 3 then tk 2 / 2 else if n = 4 then tk 3 / 3 else tk 4 / 4
    optimal (fun C => C.n = n) Chain.tau Chain.dbar invE c ∧
    optimal (fun C => C.n = n) Chain.tau Chain.sep invE c :=
  ⟨Mixing.theorem_1_2.1.1, Mixing.theorem_1_2.1.2, Mixing.theorem_1_2.2.1, Mixing.theorem_1_2.2.2.1,
    Mixing.theorem_1_2.2.2.2⟩

/-- **Corollary 1.3.**  `C(ε)` is the smallest constant such that all three distances are at most
`ε` from the time `C(ε) τ₀` on.  It is `1` for `ε ≥ 1/2`, and `ln(1/ε)` for `ε ≤ e^(-x)` with the
positive root `x` of `e^x = 1 + 2x`. -/
theorem corollary_1_3 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    IsLUB (Set.range fun k : ℕ => gamma (k+1) ε / ((k : ℝ)+1)) (universal ε) ∧
    IsLeast {b | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → C.d t ≤ ε} (universal ε) ∧
    IsLeast {b | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → C.dbar t ≤ ε} (universal ε) ∧
    IsLeast {b | ∀ (C : Chain) (t : ℝ), 0 ≤ t → b * C.tau ≤ t → C.sep t ≤ ε} (universal ε) ∧
    (1/2 ≤ ε → universal ε = 1) ∧ (∃! x : ℝ, 0 < x ∧ Real.exp x = 1+2*x) ∧ ∀ x : ℝ, 0 < x →
    Real.exp x = 1+2*x → ε ≤ Real.exp (-x) → universal ε = Real.log (1/ε) := by
  obtain ⟨a, b, c, d, e, f⟩ := Mixing.corollary_1_3.2 ε h0 h1
  exact ⟨a, b, c, d, e, Mixing.corollary_1_3.1, f⟩

/-- **(1.5)**  All quantities for the chains with two states. -/
theorem two_states :
    (∀ p ∈ probs, ∀ r : ℝ, 0 < r → ∃ C, Two C p r) ∧ ∀ (C : Chain) (p r : ℝ), Two C p r →
    C.tau = 1/r ∧ C.M = (1-p)/(r*p) ∧ C.h = 1/(r*p) ∧ C.T = 1/(r*p*(1-p)) ∧
    C.lam ⟨1, C.size⟩ = r ∧ ∀ t : ℝ, 0 ≤ t →
      C.d t = (1-p)*Real.exp (-r*t) ∧ C.dbar t = Real.exp (-r*t) ∧
      C.sep t = Real.exp (-r*t) ∧ C.u t = (1-p)/p * Real.exp (-r*t) :=
  Mixing.two_state_formula

/-- **Theorem 1.4.**  The uniform distance, for every `t > 0`. -/
theorem theorem_1_4 (C : Chain) (t : ℝ) (ht : 0 < t) :
    C.u t ≤ peak (uM t C.M) ∧ C.u t ≤ peak (uh t C.h) ∧ C.u t ≤ peak (uT t C.T) :=
  ⟨Mixing.theorem_1_4.1 C t ht, Mixing.theorem_1_4.2.1 C t ht, Mixing.theorem_1_4.2.2 C t ht⟩

/-- **Theorem 1.5.**  Separation, and total variation between two starting points. -/
theorem theorem_1_5 (C : Chain) (t : ℝ) :
    (C.T / 4 ≤ t → C.sep t ≤ Real.exp (-4 * t / C.T)) ∧
    (C.T / 8 ≤ t → C.dbar t ≤ Real.exp (-4 * t / C.T)) :=
  ⟨Mixing.theorem_1_5.1 C t, Mixing.theorem_1_5.2 C t⟩

/-- **Theorem 1.6.**  Total variation distance to the stationary law. -/
theorem theorem_1_6 (C : Chain) (t : ℝ) :
    (C.M / 2 ≤ t → C.d t ≤ 1/2 * Real.exp (-t / C.M)) ∧
    (ah * C.h ≤ t → C.d t ≤ peak (dh t C.h)) ∧
    (aT * C.T ≤ t → C.d t ≤ peak (dT t C.T)) :=
  Mixing.theorem_1_6 C t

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
    (aT*z ≤ t → ∃ C : Chain, C.n = 2 ∧ C.T = z ∧ C.d t = peak (dT t z)) := by
  have two {a : Chain → ℝ} {D : Chain → ℝ → ℝ} {b : ℝ → ℝ → ℝ} {valid : ℝ → ℝ → Prop} {q : Prop}
      (s : sharpTwo a D b valid q) (h : valid z t) :
      ∃ C : Chain, C.n = 2 ∧ a C = z ∧ D C t = b t z := by
    obtain ⟨C, p, r, hC, -, h1, h2⟩ := s z hz t h
    exact ⟨C, hC.2.2.1, h1, h2⟩
  obtain ⟨u1, u2, u3, s1, s2, d1, d2, d3⟩ := Mixing.equality_two
  exact ⟨⟨two u1 ht, two u2 ht, two u3 ht⟩, ⟨two s1, two s2⟩, two d1, two d2, two d3⟩

/-- **Theorem 1.7.**  Before those times each of these five bounds fails for some chain, `n = 3`. -/
theorem theorem_1_7 (x : ℝ) (hx : 0 < x) :
    (x < 1/4 → ∃ C : Chain, C.n = 3 ∧ Real.exp (-4*x) < C.sep (x * C.T)) ∧
    (x < 1/8 → ∃ C : Chain, C.n = 3 ∧ Real.exp (-4*x) < C.dbar (x * C.T)) ∧
    (x < 1/2 → ∃ C : Chain, C.n = 3 ∧ peak (dM x 1) < C.d (x * C.M)) ∧
    (x < ah → ∃ C : Chain, C.n = 3 ∧ peak (dh x 1) < C.d (x * C.h)) ∧
    (x < aT → ∃ C : Chain, C.n = 3 ∧ peak (dT x 1) < C.d (x * C.T)) := by
  obtain ⟨a, b, c, d, e⟩ := Mixing.theorem_1_7
  exact ⟨a x hx, b x hx, c x hx, d x hx, e x hx⟩

/-- **Corollary 1.8.**  The best constants for the total variation mixing time at the level `ε`. -/
theorem corollary_1_8 (ε : ℝ) (hε : 0 < ε) :
    (ε ≤ 1/2 * Real.exp (-(1/2)) →
      optimal (fun _ => True) Chain.M Chain.d ε (Real.log (1/(2*ε)))) ∧
    (ε ≤ phi * Real.exp (-phi) →
      optimal (fun _ => True) Chain.h Chain.d ε (peak fun p => p * Real.log ((1-p)/ε))) ∧
    (ε ≤ (Real.sqrt 2)⁻¹ * Real.exp (-(Real.sqrt 2)⁻¹) →
      optimal (fun _ => True) Chain.T Chain.d ε (peak fun p => p*(1-p)*Real.log ((1-p)/ε))) :=
  Mixing.corollary_1_8 ε hε

/-- **Proposition 7.1.**  Bounds for the supremum of the separation at the time `x T`, `x < 1/4`. -/
theorem proposition_7_1 (x : ℝ) (h0 : 0 < x) (h1 : x < 1/4) :
    (∀ C : Chain, C.sep (x*C.T) ≤ 1/(4*Real.exp 1*x)) ∧
    ∀ η : ℝ, 0 < η → ∃ C : Chain,
      1/(4*Real.exp 1*x) * (1-(1-4*x)*Real.exp (-4*x/(1-4*x))) - η < C.sep (x*C.T) :=
  Mixing.proposition_7_1 x h0 h1

end MixingHitting
