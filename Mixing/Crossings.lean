module

public import Mixing.ZeroSigns

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Mixing.AHT

theorem downward {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ g y)
    (ha : 0 < g a) (hb : g b ≤ 0) :
    ∃ c ∈ Ioc a b, g c = 0 ∧ deriv g c ≤ 0 := by
  have hc : ContinuousOn g (Icc a b) := fun y hy =>
    (hd y hy).continuousAt.continuousWithinAt
  let s := {z ∈ Icc a b | g z ≤ 0}
  have cs : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hc continuousOn_const) (fun t ht => ht.1)
  obtain ⟨c,hm⟩ := cs.exists_isLeast ⟨b,⟨hab.le,le_rfl⟩,hb⟩
  obtain ⟨⟨ac,cb⟩,gc⟩ := hm.1
  have ac' := ac.lt_of_ne (by rintro rfl; exact ha.not_ge gc)
  have prior (z : ℝ) (hz : z ∈ Ico a c) : 0 < g z :=
    lt_of_not_ge fun h => hz.2.not_ge (hm.2 ⟨⟨hz.1,hz.2.le.trans cb⟩,h⟩)
  have zero : g c = 0 := by
    obtain ⟨z,hz,h⟩ := intermediate_value_Icc' ac
      (hc.mono (Icc_subset_Icc le_rfl cb)) (show (0:ℝ) ∈ Icc (g c) (g a) from ⟨gc,ha.le⟩)
    have zc : z = c := hz.2.eq_or_lt.resolve_right fun lt => (prior z ⟨hz.1,lt⟩).ne' h
    exact zc ▸ h
  refine ⟨c,⟨ac',cb⟩,zero,?_⟩
  have l := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (hd c ⟨ac,cb⟩).hasDerivAt).1
  apply le_of_tendsto l
  filter_upwards [Ioo_mem_nhdsLT ac'] with z hz
  rw [slope_def_field,zero,sub_zero]
  exact (div_neg_of_pos_of_neg (prior z ⟨hz.1.le,hz.2⟩) (sub_neg.mpr hz.2)).le

theorem upward {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ g y)
    (ha : g a < 0) (hb : 0 ≤ g b) :
    ∃ c ∈ Ioc a b, g c = 0 ∧ 0 ≤ deriv g c := by
  obtain ⟨c,hc,hz,ds⟩ := downward (g := fun z => -g z) hab
    (fun y hy => (hd y hy).neg) (neg_pos.mpr ha) (neg_nonpos.mpr hb)
  have eq : deriv (fun z => -g z) c = -deriv g c :=
    (hd c ⟨hc.1.le,hc.2⟩).hasDerivAt.neg.deriv
  rw [eq] at ds
  exact ⟨c,hc,neg_eq_zero.mp hz,neg_nonpos.mp ds⟩

variable (n : ℕ) {x a b : ℝ}

theorem Wdiff (x : ℝ) (ha : 0 < a) (hb : b ≤ last n) :
    ∀ y ∈ Icc a b, DifferentiableAt ℝ (W n x) y :=
  fun y hy => (dW n x (ha.trans_le hy.1) ((hy.2.trans hb).trans_lt (last_lt n))).differentiableAt

theorem root_sign (hx : 0 < x) (ha : 0 < a) (hb : a ≤ last n) (hz : W n x a = 0) :
    ∃ m : ℝ, 0 < m ∧ deriv (W n x) a = m * (x-1-psi n a) := by
  rcases hb.eq_or_lt with rfl|h
  · exact sign_last n hx
  · exact zero_sign n hx ha h hz

theorem no_fall (hx : 0 < x) (ha : 0 < a) (hab : a < b) (hb : b < last n)
    (hp : 0 < W n x a) (hn : W n x b < 0) : False := by
  obtain ⟨c,hc,hz,hs⟩ := downward hab (Wdiff n x ha hb.le) hp hn.le
  obtain ⟨d,hd,he,ht⟩ := upward hb (Wdiff n x (ha.trans hab) le_rfl) hn (W_last n x).ge
  have pc := ha.trans hc.1
  have cd := hc.2.trans_lt hd.1
  obtain ⟨m,hm,em⟩ := root_sign n hx pc (hc.2.trans hb.le) hz
  obtain ⟨r,hr,er⟩ := root_sign n hx (pc.trans cd) hd.2 he
  have ht₁ : x-1-psi n c ≤ 0 := le_of_not_gt fun gt =>
    hs.not_gt (em.symm ▸ mul_pos hm gt)
  have ht₂ : x-1-psi n d < 0 := by linarith [psi_strict n pc cd hd.2]
  exact ht.not_gt (er.symm ▸ mul_neg_of_pos_of_neg hr ht₂)

end Mixing.AHT

