module

public import Mixing.BothBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Mixing.AHT

theorem left_pos {g : ℝ → ℝ} {a e : ℝ} (ha : 0 < a) (he : a < e)
    (hd : ∀ y ∈ Ioc 0 e, DifferentiableAt ℝ g y)
    (hz : g e = 0) (hs : ∀ y ∈ Ioc 0 e, g y = 0 → deriv g y < 0) :
    0 < g a := by
  have aux {t : ℝ} (ht : 0 < t) (hu : t < e) (hn : g t < 0) : False := by
    obtain ⟨c,hc,hz',hp⟩ := upward hu (fun y hy => hd y ⟨ht.trans_le hy.1,hy.2⟩) hn hz.ge
    exact hp.not_gt (hs c ⟨ht.trans hc.1,hc.2⟩ hz')
  by_contra! h
  rcases h.eq_or_lt with eq|lt
  · have lim := (hasDerivAt_iff_tendsto_slope_left_right.mp
      (hd a ⟨ha,he.le⟩).hasDerivAt).2
    have ev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a e ∧ _root_.slope g a t < 0 :=
      Filter.Eventually.and (Ioo_mem_nhdsGT he) (lim.eventually (gt_mem_nhds (hs a ⟨ha,he.le⟩ eq)))
    obtain ⟨t,ht,hn⟩ := ev.exists
    rw [slope_def_field,eq,sub_zero,div_lt_iff₀ (sub_pos.mpr ht.1),zero_mul] at hn
    exact aux (ha.trans ht.1) ht.2 hn
  · exact aux ha he lt

variable (n : ℕ) {x : ℝ}

theorem S_increase (hx : 0 < x) (hu : x ≤ 1) : S (n+1) x < S (n+2) x := by
  have d : ∀ y ∈ Ioc 0 (last n), DifferentiableAt ℝ (W n x) y :=
    fun y hy => (dW n x hy.1 (hy.2.trans_lt (last_lt n))).differentiableAt
  have h : ∀ y ∈ Ioc 0 (last n), W n x y = 0 → deriv (W n x) y < 0 := by
    intro y hy hz
    obtain ⟨r,hr,e⟩ := root_sign n hx hy.1 hy.2 hz
    have l := hy.2.trans_lt (last_lt n)
    have hp : 0 < psi n y := div_pos (mul_pos hy.1 (sub_pos.mpr l)) (den_pos n l)
    rw [e]
    exact mul_neg_of_pos_of_neg hr (by linarith)
  obtain ⟨t,ht,e⟩ := mean_curve n hx le_rfl le_rfl (last_pos n)
  have q := mul_pos (amplitude_pos n ht.1 (ht.2.trans (last_lt n)) x)
    (left_pos ht.1 ht.2 d (W_last n x) h)
  rw [e,curve_zero n hx.le,curve_last n hx.le,lt_div_iff₀ (sub_pos.mpr (last_pos n)),zero_mul] at q
  exact sub_pos.mp q

theorem S_decrease (hu : 1 + last n < x) : S (n+2) x < S (n+1) x := by
  have hx : 0 < x := by linarith [last_pos n]
  have d : ∀ y ∈ Ioc 0 (last n), DifferentiableAt ℝ (W n x) y :=
    fun y hy => (dW n x hy.1 (hy.2.trans_lt (last_lt n))).differentiableAt
  have pe : psi n (last n) = last n := by
    have he : 1-last n = (n+1:ℝ)/(n+2:ℝ) := by unfold last; field_simp; ring
    rw [psi,den,he,last]
    field_simp
    ring
  have h : ∀ y ∈ Ioc 0 (last n), -W n x y = 0 → deriv (fun z => -W n x z) y < 0 := by
    intro y hy hz
    obtain ⟨r,hr,e⟩ := root_sign n hx hy.1 hy.2 (neg_eq_zero.mp hz)
    have hp : psi n y ≤ last n := by
      rcases hy.2.eq_or_lt with rfl|lt
      · exact pe.le
      · exact (psi_strict n hy.1 lt le_rfl).le.trans_eq pe
    change deriv (-W n x) y < 0
    rw [(d y hy).hasDerivAt.neg.deriv,e]
    exact neg_neg_of_pos (mul_pos hr (by linarith))
  obtain ⟨t,ht,e⟩ := mean_curve n hx le_rfl le_rfl (last_pos n)
  have u := left_pos (g := fun z => -W n x z) ht.1 ht.2
    (fun y hy => (d y hy).neg) (by simp [W_last]) h
  have q := mul_neg_of_pos_of_neg (amplitude_pos n ht.1 (ht.2.trans (last_lt n)) x)
    (neg_pos.mp u)
  rw [e,curve_zero n hx.le,curve_last n hx.le,div_lt_iff₀ (sub_pos.mpr (last_pos n)),zero_mul] at q
  exact sub_neg.mp q

end Mixing.AHT

