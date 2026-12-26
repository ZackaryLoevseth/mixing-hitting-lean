module

public import Mixing.Transfer

@[expose] public section

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace Mixing.AHT
variable {a b : ℝ} {f : ℝ → ℝ}

theorem sm_family {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (hp : Continuous p)
    (hn : ∀ x, p x ≠ 0) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun z : ℝ × ℝ => sm (p z.1) (g z.1) z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ => Real.exp (z.2/p z.1) * g z.1 z.2) :=
    ((continuous_snd.div (hp.comp continuous_fst) (fun z => hn z.1)).rexp).mul hg
  have hi : Continuous (fun z : ℝ × ℝ => ∫ y in (0:ℝ)..z.2, Real.exp (y/p z.1) * g z.1 y) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x y => Real.exp (y/p x) * g x y) hc
  exact (((continuous_snd.neg.div (hp.comp continuous_fst) (fun z => hn z.1)).rexp).div
    (hp.comp continuous_fst) (fun z => hn z.1)).mul hi

theorem sm_slice {G : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry G)) (x : ℝ) :
    Continuous (fun z => G z x) :=
  h.comp (show Continuous (fun z : ℝ => (z,x)) by fun_prop)

theorem family_slope {p q : ℝ → ℝ} (cp : Continuous p) (cq : Continuous q)
    (np : ∀ z, p z ≠ 0) (nq : ∀ z, q z ≠ 0) (hf : Continuous f) (x : ℝ) :
    Continuous (fun z => slope (p z) (q z) f x) := by
  have h : Continuous (Function.uncurry (fun z => sm (q z) f)) :=
    sm_family (g := fun _ => f) cq nq (hf.comp continuous_snd)
  have k : Continuous (Function.uncurry (fun z => sm (p z) (sm (q z) f))) :=
    sm_family (g := fun z => sm (q z) f) cp np h
  have h₁ := sm_slice h x
  have h₂ := sm_slice k x
  unfold slope flux
  exact ((((show Continuous (fun _ : ℝ => f x) from continuous_const).sub h₁).div cq nq).sub
    ((h₁.sub h₂).div cp np)).div cp np

theorem clamp {G : ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p q : ℝ → ℝ, Continuous p → Continuous q → (∀ z, p z ≠ 0) →
       (∀ z, q z ≠ 0) → Continuous (fun z => G (p z) (q z))) :
    Tendsto (fun z : ℝ => G (a+z) (b-z)) (𝓝 0) (𝓝 (G a b)) := by
  let p := fun z : ℝ => max (a/2) (a+z)
  let q := fun z : ℝ => max (b/2) (b-z)
  have cp : Continuous p := by unfold p; fun_prop
  have cq : Continuous q := by unfold q; fun_prop
  have np (z) : p z ≠ 0 := (lt_of_lt_of_le (half_pos ha) (le_max_left _ _)).ne'
  have nq (z) : q z ≠ 0 := (lt_of_lt_of_le (half_pos hb) (le_max_left _ _)).ne'
  have ht := (h p q cp cq np nq).tendsto 0
  rw [show p 0 = a by simp [p,half_le_self ha.le],
    show q 0 = b by simp [q,half_le_self hb.le]] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhds (show -(a/2) < 0 by linarith) (half_pos hb)] with z hz
  dsimp only [p,q]
  rw [max_eq_right (show a/2 ≤ a+z by linarith [hz.1]),
    max_eq_right (show b/2 ≤ b-z by linarith [hz.2])]

theorem slope_limit (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (x : ℝ) :
    Tendsto (fun z : ℝ => slope (a+z) (b-z) f x) (𝓝 0) (𝓝 (slope a b f x)) := by
  exact clamp (G := fun u v => slope u v f x) ha hb
    (fun _ _ cp cq np nq => family_slope cp cq np nq hf x)

theorem optimum (ha : 0 < a) (hb : 0 < b) (hf : Continuous f) (x : ℝ) (hab : a ≤ b)
    (h : ∀ c d : ℝ, 0 < c → 0 < d → a+b = c+d → sm a (sm b f) x ≤ sm c (sm d f) x) :
    0 ≤ slope a b (sm a (sm b f)) x ∧
      (a < b → slope a b (sm a (sm b f)) x = 0) := by
  let g := sm a (sm b f)
  have q (z : ℝ) (hz : 0 < a+z) (hz' : 0 < b-z) :
      0 ≤ z*(a-b+z)*slope (a+z) (b-z) g x := by
    have e := sub_nonneg.mpr (h _ _ hz hz' (by ring))
    rw [transfer ha hb hz hz' hf (by ring),show a*b-(a+z)*(b-z) = z*(a-b+z) by ring] at e
    exact e
  have lim := slope_limit ha hb (csm ha (csm hb hf)) x
  have pos : 0 ≤ slope a b g x := by
    apply ge_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
    filter_upwards [Ioo_mem_nhdsLT (show -a < 0 by linarith)] with z hz
    have e := q z (by linarith [hz.1]) (by linarith [hz.2])
    exact nonneg_of_mul_nonneg_right e (mul_pos_of_neg_of_neg hz.2 (by linarith [hz.2]))
  refine ⟨pos,fun hlt => le_antisymm ?_ pos⟩
  apply le_of_tendsto (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with z hz
  have e := q z (by linarith [hz.1]) (by linarith [hz.2])
  by_contra! hpos
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz.1
    (show a-b+z < 0 by linarith [hz.2])) hpos).not_ge e
end Mixing.AHT

