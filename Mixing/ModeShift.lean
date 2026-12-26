module

public import Mixing.DensityShape

@[expose] public section

noncomputable section
open Finset
namespace Mixing.AHT
variable {a b c x : ℝ} {f : ℝ → ℝ}

def Good (f : ℝ → ℝ) : Prop :=
  f = (fun _ => 1) ∨ (Differentiable ℝ f ∧ f 0 = 0 ∧ Shape (deriv f))

theorem Good.cont (h : Good f) : Continuous f := by
  rcases h with rfl|h
  · exact continuous_const
  · exact h.1.continuous

theorem Good.density (h : Good f) (ha : 0 < a) : Shape (deriv (sm a f)) := by
  rcases h with rfl|⟨hd,hz,hs⟩
  · exact shape_one ha
  · rw [derivative_sm ha hd hs.diff.continuous hz]
    exact hs.smoothed ha

theorem Good.next (h : Good f) (ha : 0 < a) : Good (sm a f) :=
  Or.inr ⟨fun x => (dsm ha h.cont x).differentiableAt,sm_zero _ _, h.density ha⟩

theorem good_rep {s : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∃ f : ℝ → ℝ, Good f ∧ ∀ t, 0 ≤ t → F s a t = f t := by
  induction s using Finset.induction_on with
  | empty =>
    let : MeasureTheory.IsProbabilityMeasure exponentials := exp_prob
    exact ⟨fun _ => 1,Or.inl rfl,fun t ht => by simp [F,total,ht]⟩
  | @insert i s hi ih =>
    have h := fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨f,hc,hf⟩ := ih h
    rcases (ha i (mem_insert_self _ _)).eq_or_lt with hz|hp
    · exact ⟨f,hc,by rw [extend_zero hi hz.symm]; exact hf⟩
    · exact ⟨sm (a i) f,hc.next hp,extend hi h hp hf⟩

theorem ode (ha : 0 < a) (hf : Continuous f) (x : ℝ) :
    sm a f x + a * deriv (sm a f) x = f x := by
  rw [(dsm ha hf x).deriv,flux,mul_div_cancel₀ _ ha.ne']
  ring

theorem impossible (hb : 0 < b) (hc : 0 < c) (hbc : b < c) (hx : 0 < x)
    (hf : Shape f) (h₁ : 0 ≤ deriv (sm b f) x) (h₂ : deriv (sm c f) x = 0) : False := by
  have h := later hc (hf.smoothed hb) hx h₁
  have v := ode hc (csm hb hf.diff.continuous) x
  have w := ode hb (csm hc hf.diff.continuous) x
  rw [commute hb hc hf.diff.continuous] at w
  have e := ode hc hf.diff.continuous x
  rw [h₂,mul_zero,add_zero] at e
  have u := ode hb hf.diff.continuous x
  linarith only [u,v,w,e,mul_nonneg hb.le h₁,mul_pos (sub_pos.mpr hbc) h]

theorem slope_density (ha : 0 < a) (hb : 0 < b) (hf : Good f) (x : ℝ) :
    slope a b f x = deriv (sm b (deriv (sm a f))) x := by
  rw [slope_eq ha hb hf.cont, commute ha hb hf.cont,
    derivative_sm hb (fun y => (dsm ha hf.cont y).differentiableAt)
      (hf.density ha).diff.continuous (sm_zero _ _)]
end Mixing.AHT

