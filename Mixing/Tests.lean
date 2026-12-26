module

public import Mixing.VariationM

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- Centered action on a test in [0,1]. -/
def evolve (t : ℝ) (F : C.V → ℝ) := C.synth (fun j => C.coeff F j * C.q t j)

theorem test_bound (t d₀ : ℝ) (bd : ∀ F : C.V → ℝ, (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
    ∀ x : C.V, (∀ y, C.evolve t F y ≤ C.evolve t F x) → C.evolve t F x ≤ d₀) :
    C.d t ≤ d₀ := by
  refine ciSup_le fun x => ciSup_le fun A => ?_
  let w := C.synth (C.amp t x)
  have aux (F : C.V → ℝ) (hf : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
      C.R.E (fun z => w z * F z) ≤ d₀ := by
    obtain ⟨y, _, hy⟩ := exists_max_image univ (C.evolve t F) univ_nonempty
    refine le_trans (le_of_eq ?_) ((hy x (mem_univ _)).trans (bd F hf y fun z => hy z (mem_univ _)))
    unfold w
    rw [C.expansion.dual]
    exact sum_congr rfl fun j _ => by unfold amp; ring
  let F : C.V → ℝ := fun z => if z ∈ A then 1 else 0
  have e : C.R.E (fun z => w z * F z) = (∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.pi z := by
    unfold Coal.Rev.E
    rw [← sum_subset (subset_univ A) (fun z _ hn => by simp [F, hn]), ← sum_sub_distrib]
    refine sum_congr rfl fun z hz => ?_
    have h := (div_eq_iff (C.R.pi_pos z).ne').mp (C.kernel t x z)
    change C.P t x z = (1 + w z) * C.pi z at h
    simp only [F, ite_eq_left hz, mul_one, pi] at *
    linarith
  rw [← e, abs_le]
  refine ⟨?_, aux F (fun z => by unfold F; split <;> simp)⟩
  have hn := aux (fun z => 1-F z) (fun z => by unfold F; split <;> simp)
  simp only [mul_sub, mul_one, C.R.E_sub, w, C.expansion.mean] at hn ⊢
  linarith

theorem test_variance (F : C.V → ℝ) (hf : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    ∑ j ∈ C.modes, (C.coeff F j)^2 ≤ C.R.E F * (1-C.R.E F) := by
  have bd : C.R.E (fun z => C.synth (C.coeff F) z * F z + C.R.E F * F z) ≤ C.R.E F := by
    apply C.R.E_mono
    intro z
    have hh := C.expansion.full F z
    nlinarith [(hf z).1, (hf z).2]
  rw [C.R.E_add, C.expansion.dual, C.R.E_smul] at bd
  simp only [sq]
  linarith

theorem synth_energy (a : C.V → ℝ) :
    C.R.E (fun z => C.synth a z * C.R.L (C.synth a) z) =
      ∑ j ∈ C.modes, (a j)^2 * C.l j := by
  rw [C.expansion.dual]
  refine sum_congr rfl fun j hj => ?_
  have e : C.coeff (C.R.L (C.synth a)) j = C.l j * a j := by
    unfold coeff
    rw [C.R.form_symm]
    simp_rw [C.basisData.eigen, mul_left_comm (C.synth a _) (C.l j),
      mul_comm (C.synth a _) (C.f j _)]
    rw [C.R.E_smul, ← C.expansion.project a j hj]
    rfl
  rw [e]
  ring
end Mixing.Chain
