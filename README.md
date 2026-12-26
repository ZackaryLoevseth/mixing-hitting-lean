# Lean proofs for "Best constants between mixing times and hitting times of reversible Markov chains"

The paper is public at https://hexagonmath.org/2612.08757 (19 pages, December 2026, not peer reviewed), and a copy is in [paper/](paper/). The numbers of theorems below are the paper's.

Every theorem, corollary and proposition of the paper is proved here in Lean 4 with Mathlib, for the Markov chain itself in continuous time: exponential waiting times, first hitting times as integrals over paths, and exp(tQ) as the law of the chain at time t. There is no `sorry` in any proof and no extra hypothesis, and the only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## Where to start

- [Challenge.lean](Challenge.lean) has all definitions and the 13 main statements, without proofs. It needs only Mathlib and has 300 lines. Whether the Lean statements say what the paper says can be judged from this file alone.
- [Solution.lean](Solution.lean) proves the same 13 statements from the library in `Mixing/` and `Coal/`.
- [paper/mixing-hitting.pdf](paper/mixing-hitting.pdf) has the proofs written out for a reader.
- [formalization.yaml](formalization.yaml) has the sources, other Lean work on the subject, the differences between the paper and the Lean statements, and how AI was used.

`Challenge.lean` contains the word `sorry` 13 times, because its statements have no proofs on purpose. Lean's own tool `lake comparator` checks that `Solution.lean` proves exactly these statements with exactly these definitions.

## Earlier work

Theorem 1.1, Theorem 1.2 and the first part of Corollary 1.3 are also proved in a [note by Adrián Vázquez Velasco](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fc2798fcda4a6699d6183de24ca9ae295fe6b175/results/analysis-probability-and-optimization/s0190-aldous-fill-kemeny-sharp-mixing-profile/PROOF.md) dated 22 December 2026, the first public proof that we know of. The proof here was found independently one day later. The upper bounds behind the best constants for M follow from a theorem of Hermon (2022). As far as we know, the best constants for h and T in the paper are new, except those for the spectral gap in Lemma 5.1. The paper has the full references.

## What is proved

A chain moves on a finite set of n ≥ 2 states, irreducible and reversible with respect to π, with eigenvalues 0 = λ₁ < λ₂ ≤ … ≤ λₙ of −Q. d, d̄, s and u are the total variation distance from π, the largest total variation distance between two rows, the separation and the uniform distance. τ₀ is Kemeny's constant, M the largest mean hitting time from π, h the largest mean hitting time, T the largest mean commute time. S_k(x) is the probability that the sum of k independent exponential variables with mean 1 is more than kx, and t_k is the time at which that sum is exceeded with probability 1/e.

| Paper | Statement | In `Challenge.lean` | In the library |
|---|---|---|---|
| Theorem 1.1 | s(t) ≤ P(Σ_{j≥2} E_j/λ_j > t) ≤ max_{1≤k≤n−1} S_k(t/τ₀) for every chain and t ≥ 0 | `theorem_1_1` | `bounds_1_4` |
| | Over all chains with n states the suprema of d(xτ₀), d̄(xτ₀) and s(xτ₀) are all equal to max_{1≤k≤n−1} S_k(x), for every n ≥ 2 and x > 0 | `theorem_1_1` | `theorem_1_1` |
| Theorem 1.2 | The smallest C with τ₁ ≤ C·τ₀ for every chain is t₄/4, and 1.0879981719 < t₄/4 < 1.0879981720. The same constant for the separation. For n states it is 1, t₂/2, t₃/3 for n = 2, 3, 4, and t₄/4 from n = 5 on | `theorem_1_2` | `theorem_1_2` |
| Corollary 1.3 | The best constant C(ε) for every level 0 < ε < 1, for d, d̄ and s. C(ε) = 1 for ε ≥ 1/2, and C(ε) = ln(1/ε) for ε ≤ e^(−x₁), where x₁ is the only positive root of eˣ = 1 + 2x | `corollary_1_3` | `corollary_1_3` |
| (1.5) | All formulas for the chains with two states | `two_states` | `two_state_formula` |
| Theorem 1.4 | The three bounds for u(t) with M, h and T, for every t > 0 | `theorem_1_4` | `theorem_1_4` |
| Theorem 1.5 | s(t) ≤ e^(−4t/T) for t ≥ T/4, d̄(t) ≤ e^(−4t/T) for t ≥ T/8 | `theorem_1_5` | `theorem_1_5` |
| Theorem 1.6 | The three bounds for d(t) with M, h and T in their ranges of t | `theorem_1_6` | `theorem_1_6` |
| After Theorem 1.6 | Every bound in these three theorems is an equality for a chain with two states, for each allowed time and each value of the parameter | `bounds_attained` | `equality_two` |
| Theorem 1.7 | Before those ranges each of the five bounds fails for a chain with three states | `theorem_1_7` | `theorem_1_7` |
| Corollary 1.8 | The three best factors for the mixing time of d. The mixing time is a minimum | `corollary_1_8` | `corollary_1_8` |
| Lemma 2.1 (Micchelli and Willoughby) | The products (A − θ₁)…(A − θ_k) have no negative entry | | `MicchelliWilloughby.micchelli_willoughby` (without `Mixing.`) |
| Proposition 2.2 | The first inequality of Theorem 1.1 | `theorem_1_1` | `sep_spectral` |
| Lemma 2.3 (Abbe, Huang and Telatar) | P(Σ a_i E_i > x) ≤ max_k S_k(x) for weights a_i ≥ 0 with sum 1 | | `AHT.abbe_huang_telatar` |
| Lemma 2.4 | The density of a weighted sum of at least two exponential variables first increases and then decreases | | `AHT.lemma_2_4` |
| Lemma 2.5 | One smaller weight never gives more than the two equal cases next to it, and which of S_k(x), S_{k+1}(x) is larger for x ≤ 1 and for x > (k+2)/(k+1) | | `AHT.mixed_bound`, `AHT.S_increase`, `AHT.S_decrease` |
| Lemma 5.1 | λ_j ≥ 4/T, T ≤ 2h, T ≤ 4M, and so λ_j ≥ 2/h and λ_j ≥ 1/M | | `lemma_5_1` |
| Lemma 6.1 | The estimate for one eigenvalue behind the bound with h in Theorem 1.6, in squared form | | `hit_mode` |
| Proposition 7.1 | Both bounds for sup s(xT), 0 < x < 1/4 | `proposition_7_1` | `proposition_7_1` |
| | The lower one is reached by an explicit chain with three states, the upper one holds for every x > 0 | | `sep_lower_path`, `sep_upper_all` |

The names in the third column begin with `MixingHitting.`, those in the last one with `Mixing.`, except Lemma 2.1.

Checks of the definitions:

| Statement | In `Challenge.lean` | In the library |
|---|---|---|
| The entry (x, y) of exp(tQ) is the probability that the chain from x is in y at time t, for every t ≥ 0 | `transition_law` | `semigroup_process_law` |
| τ₀ = Σ_y π(y) E_x H_y for every x | `kemeny_identity` | `kemeny_identity` |
| S_k(x) = e^(−kx) Σ_{j<k} (kx)^j/j! | | `erlang_formula` |
| The quantile γ_k(ε) is positive and is exceeded with probability exactly ε | | `gamma_spec` |
| The suprema over p on the right sides of Theorems 1.4 and 1.6 are maxima | | `peak_profiles` |

## Two translations of the statements

A proof in Lean is only as good as the translation of the statement. So the statements were translated twice, from one sheet with the statements of the paper: by OpenAI's Codex (`Mixing/Definitions.lean` and `Mixing/Statements.lean`), and by a ChatGPT chat that didn't see Codex's file (`Mixing/SecondReading.lean`). All twelve statements are proved in both translations (`Final.lean`). Anthropic's Claude wrote the sheet, compared it with the paper, and read both translations against it. A misreading that all of them share isn't excluded by this.

## What is not covered

- Discrete time: Remark 1.11 and the end of Section 6.
- Lemma 4.1, the crossing points x_k. The Lean proofs of Theorem 1.2 and Corollary 1.3 do without it.
- The remark that the suprema in Theorem 1.1 are not attained in general.
- The formulas after Theorem 1.4 for the right sides of the bounds, and all decimals except those of t₄/4: Table 1, the values t₂/2 and t₃/3, x₁, the factors at ε = 1/4, the table in Section 4.
- The other remarks in Section 1, the section "Computations", and everything quoted from other papers for comparison.

## Where the Lean proof differs from the paper's

- **Sharpness in Theorem 1.1.** Another family of chains (`Ladder.lean`): the ladder of the paper with a small extra rate to every state, and the extra states sit on top of the ladder. The limit is taken in the matrix exponential, not through the eigenvalues.
- **Lemmas 2.3 and 2.5.** The same plan. The last step looks at the sign of a derivative at its zeros. No Laplace transform is used.
- **Corollary 1.3.** S_k(1) ≤ 1/2 comes from pairing terms of the exponential series, not from the central limit theorem, and C(ε) ≥ 1 from an explicit bound, not from the law of large numbers.
- **Theorem 1.2.** The finite comparisons up to k = 11 are done in exact fractions.

## Which files to read

To judge whether the Lean statements say what the paper says, `Challenge.lean` is enough. The rest of the statements is in these files:

1. `Mixing/Statements.lean`: the statements as the library proves them, with the definitions of `Challenge.lean`, which are repeated in `Coal/Definitions.lean` and `Mixing/Definitions.lean` (and one, `Rev.E`, in `Coal/Reversible.lean`).
2. `Mixing/SecondReading.lean`, 337 lines: definitions and statements in the other translation.
3. `Final.lean`: every statement in both translations, closed by its proof.

Everything else is proof. The folder `Coal` has the part that is needed here of the library in [coalescence-lean](https://github.com/ZackaryLoevseth/coalescence-lean).

## Programs

`programs/` has the Python programs behind the section "Computations" of the paper, with their output in `programs/output/`. They are tests, no proof depends on them. They need numpy, scipy, mpmath and sympy.

| Program | What it tests |
|---|---|
| `theorem_1_1.py` | s(t) against P(Σ_{j≥2} E_j/λ_j > t), random chains, 50 digits |
| `theorem_1_1_climb.py` | Climbs towards large values of s(xτ₀) and d̄(xτ₀) and compares them with max_k S_k(x) |
| `lemma_2_1.py`, `lemma_2_5.py` | The formulas in the proofs of these two lemmas |
| `section_3_chains.py` | The chains of Section 3 come close to the suprema |
| `section_4_table.py` | The table and the finite comparisons in Section 4, partly in interval arithmetic |
| `theorem_1_4.py`, `theorem_1_5.py`, `theorem_1_6.py`, `theorem_1_6_M.py` | The bounds of these theorems, climbing towards the largest ratio of the two sides |
| `theorem_1_7.py` | The expansions behind Theorem 1.7 for 25 chains, 60 digits |
| `discrete_time.py` | The same bounds for powers of a transition matrix |
| `section_5_6_steps.py`, `constants.py` | The displayed steps of the proofs in Sections 5 and 6, their algebra, and the constants at level 1/4 |

## How it was checked

- GitHub builds everything from a fresh copy at every change (Actions, "Build").
- `lake comparator` compared `Solution.lean` with `Challenge.lean`. Lean's kernel and two independent checkers, nanoda and con-ron, accepted the proofs with only the three standard axioms allowed: `logs/comparator.txt`.
- As a control, the same check refused copies of `Challenge.lean` with one changed constant, hypothesis or definition each, and a proof that doesn't fit its statement: `logs/controls.txt`.
- Google's Gemini compared the definitions and statements of `Challenge.lean` and `formalization.yaml` with the paper, in a copy with two deliberate errors. It found both and no other.
- `Final.lean` prints the axioms behind 36 theorems, among them all twelve statements in both translations: `logs/axioms.txt`.
- The sources have no `sorry`, no new axioms, no `native_decide`, no unsafe code and no options that switch checks off.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
lake env lean Final.lean
scripts/verify-comparator.sh
```

The last script needs Linux and `bubblewrap`. It comes from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache 2.0).

## Credit

OpenAI's Codex (gpt-6.3-astra) wrote the first translation of the statements and all proofs in `Mixing`, except Lemma 2.1. Anthropic's Claude wrote the proof of Lemma 2.1, the library in `Coal`, `Challenge.lean` and `Solution.lean`, and checked the result. A ChatGPT chat (GPT-6 Astra Pro) wrote the second translation. The paper says who found its results and proofs, and names the earlier work that they rest on or contain.

## Licence

Apache 2.0, see [LICENSE](LICENSE). The paper in `paper/` is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
