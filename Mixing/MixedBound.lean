module

public import Mixing.Crossings

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace Mixing.AHT

def weights (n : ℕ) (p : ℝ) (i : ℕ) :=
  if i = n+1 then p else (1-p)/(n+1:ℝ)

def curve (n : ℕ) (x p : ℝ) := 1-F (range (n+2)) (weights n p) x

variable (n : ℕ) {x a : ℝ}

theorem weights_first (p : ℝ) : weights n p 0 = (1-p)/(n+1:ℝ) := by simp [weights]
theorem weights_last (p : ℝ) : weights n p (n+1) = p := by simp [weights]
theorem weights_left (p : ℝ) {i : ℕ} (h : i ∈ range (n+1)) :
    weights n p i = (1-p)/(n+1:ℝ) := by simp [weights,(mem_range.mp h).ne]

theorem curve_cont (x : ℝ) : ContinuousOn (curve n x) (Set.Icc 0 (last n)) := by
  have hw : Continuous (weights n) := continuous_pi fun i => by unfold weights; split <;> fun_prop
  intro p hp
  have pos : 0 < weights n p 0 := by
    rw [weights_first]
    exact div_pos (sub_pos.mpr (hp.2.trans_lt (last_lt n))) (by positivity)
  have hc := continuous_F (mem_range.mpr (by omega : 0 < n+2)) pos x
  exact (continuousAt_const.sub (hc.comp hw.continuousAt)).continuousWithinAt

theorem curve_zero (hx : 0 ≤ x) : curve n x 0 = S (n+1) x := by
  have h : ∑ i ∈ range (n+1), weights n 0 i = 1 := by
    rw [sum_congr rfl (fun i hi => weights_left n 0 hi)]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sub_zero]
    field_simp
  rw [curve,range_add_one,extend_zero (notMem_range_self) (weights_last n 0),
    flat (by simp : 0 < (range (n+1)).card) (fun i hi => weights_left n 0 hi) h hx,
    card_range,sub_sub_cancel]

theorem curve_last (hx : 0 ≤ x) : curve n x (last n) = S (n+2) x := by
  have e : ∀ i ∈ range (n+2), weights n (last n) i = last n := by
    intro i _
    unfold weights last
    split
    · rfl
    · field_simp
      ring
  have h : ∑ i ∈ range (n+2), weights n (last n) i = 1 := by
    rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul,last]
    push_cast
    field_simp
  rw [curve,flat (by simp : 0 < (range (n+2)).card) e h hx,card_range,sub_sub_cancel]

theorem curve_mixed (hx : 0 ≤ x) (ha : 0 < a) (hu : a < 1) :
    curve n x a = mixed (n+1) a x := by
  have hb : 0 < (1-a)/(n+1:ℝ) := div_pos (sub_pos.mpr hu) (by positivity)
  have e := weights_last n a
  have h := extend (s := range (n+1)) (i := n+1) (a := weights n a) notMem_range_self
    (fun _ hi => hb.le.trans_eq (weights_left n a hi).symm) (ha.trans_eq e.symm)
    (block_F hb (fun _ hi => weights_left n a hi)) x hx
  rw [curve,range_add_one,h,card_range,e,mixed,Nat.cast_add,Nat.cast_one]

theorem curve_d (hx : 0 ≤ x) (ha : 0 < a) (hu : a < 1) :
    HasDerivAt (curve n x) (amplitude n x a * W n x a) a := by
  apply (dmixed n hx ha hu).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha hu] with p hp
  exact curve_mixed n hx hp.1 hp.2

theorem mean_curve (hx : 0 < x) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ last n) (h : l < r) :
    ∃ p ∈ Set.Ioo l r, amplitude n x p * W n x p = (curve n x r-curve n x l)/(r-l) := by
  apply exists_hasDerivAt_eq_slope _ _ h ((curve_cont n x).mono (Set.Icc_subset_Icc hl hr))
  intro y hy
  exact curve_d n hx.le (hl.trans_lt hy.1) ((hy.2.trans_le hr).trans (last_lt n))

theorem mixed_bound (hx : 0 < x) (ha : 0 < a) (hb : a < last n) :
    mixed (n+1) a x ≤ max (S (n+1) x) (S (n+2) x) := by
  rw [← curve_mixed n hx.le ha (hb.trans (last_lt n)),
    ← curve_zero n hx.le,← curve_last n hx.le]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  obtain ⟨p,hp,ep⟩ := mean_curve n hx le_rfl hb.le ha
  obtain ⟨q,hq,eq⟩ := mean_curve n hx ha.le le_rfl hb
  have pp := amplitude_pos n hp.1 ((hp.2.trans hb).trans (last_lt n)) x
  have pq := amplitude_pos n (ha.trans hq.1) (hq.2.trans (last_lt n)) x
  have pos : 0 < amplitude n x p * W n x p := ep.symm ▸ div_pos (sub_pos.mpr h₁) (sub_pos.mpr ha)
  have neg : amplitude n x q * W n x q < 0 :=
    eq.symm ▸ div_neg_of_neg_of_pos (sub_neg.mpr h₂) (sub_pos.mpr hb)
  apply no_fall n hx hp.1 (hp.2.trans hq.1) hq.2
  · exact pos_of_mul_pos_right pos pp.le
  · exact lt_of_not_ge fun h => neg.not_ge (mul_nonneg pq.le h)

end Mixing.AHT

