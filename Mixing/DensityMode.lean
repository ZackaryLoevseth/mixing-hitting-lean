module

public import Mixing.ModeShift

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Mixing.AHT

/-- A bounded CDF rules out a nondecreasing positive density on a half-line. -/
theorem Shape.mode {g : ℝ → ℝ} (hg : Differentiable ℝ g) (z : g 0 = 0)
    (shape : Shape (deriv g)) (v0 : deriv g 0 = 0) (c : Continuous (deriv (deriv g)))
    (pos : ∃ t, 0 < t ∧ 0 < g t) (cap : ∀ t, 0 ≤ t → g t ≤ 1) :
    ∃ m : ℝ, 0 < m ∧ deriv (deriv g) m = 0 ∧
      (∀ x : ℝ, 0 < x → x < m → 0 < deriv (deriv g) x) ∧
      ∀ x : ℝ, m < x → deriv (deriv g) x < 0 := by
  obtain ⟨t,ht,hgt⟩ := pos
  obtain ⟨a,ha,e⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht
    hg.continuous.continuousOn (fun x _ => (hg x).hasDerivAt)
  have va : 0 < deriv g a := by rw [e,z,sub_zero,sub_zero]; exact div_pos hgt ht
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g)) ha.1
    shape.diff.continuous.continuousOn (fun x _ => (shape.diff x).hasDerivAt)
  have up : 0 < deriv (deriv g) u := by rw [eu,v0,sub_zero,sub_zero]; exact div_pos va ha.1
  let b := (2-g a)/deriv g a+a
  have ab : a < b := lt_add_of_pos_left _ (div_pos (by linarith [cap a ha.1.le]) va)
  obtain ⟨d,hd,ed⟩ := exists_hasDerivAt_eq_slope g (deriv g) ab
    hg.continuous.continuousOn (fun x _ => (hg x).hasDerivAt)
  have vd : deriv g d < deriv g a := by
    rw [ed,div_lt_iff₀ (sub_pos.mpr ab),show b-a = (2-g a)/deriv g a by unfold b; ring,
      mul_div_cancel₀ _ va.ne']
    linarith [cap b (ha.1.trans ab).le]
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g)) hd.1
    shape.diff.continuous.continuousOn (fun x _ => (shape.diff x).hasDerivAt)
  have down : deriv (deriv g) w < 0 := by
    rw [ew]
    exact div_neg_of_neg_of_pos (sub_neg.mpr vd) (sub_pos.mpr hd.1)
  obtain ⟨m,hm,em⟩ := intermediate_value_Icc' (hu.2.trans hw.1).le c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (deriv (deriv g) w) (deriv (deriv g) u) from ⟨down.le,up.le⟩)
  have mp := hu.1.trans_le hm.1
  exact ⟨m,mp,em,fun _ hx hxm => lt_of_not_ge fun h => (shape.drop hx hxm h).ne em,
    fun _ h => shape.drop mp h em.le⟩

theorem positive_F (s : Finset ℕ) (a : ℕ → ℝ) : ∃ t : ℝ, 0 < t ∧ 0 < F s a t := by
  let : IsProbabilityMeasure exponentials := exp_prob
  let B := fun n : ℕ => {ω | total s a ω ≤ (n:ℝ)+1}
  have all : (⋃ n, B n) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (total s a ω)
    exact Set.mem_iUnion.mpr ⟨n,by change total s a ω ≤ (n:ℝ)+1; linarith⟩
  have e : ¬ ∀ n, exponentials (B n) = 0 := by
    rw [← measure_iUnion_null_iff,all,measure_univ]
    exact one_ne_zero
  obtain ⟨n,hn⟩ := not_forall.mp e
  exact ⟨n+1,by positivity,ENNReal.toReal_pos hn (measure_ne_top _ _)⟩

/-- The density is identified by its CDF derivative and its integral on each finite interval. -/
theorem lemma_2_4 {s : Finset ℕ} {a : ℕ → ℝ} (size : 2 ≤ s.card)
    (ha : ∀ i ∈ s, 0 < a i) :
    ∃ v : ℝ → ℝ, Differentiable ℝ v ∧ v 0 = 0 ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (F s a) (v t) t ∧ 0 ≤ v t) ∧
      (∀ l r : ℝ, 0 ≤ l → l ≤ r →
        (∫ t in l..r, v t) = exponentials.real {ω | l < total s a ω ∧ total s a ω ≤ r}) ∧
      ∃ m : ℝ, 0 < m ∧ deriv v m = 0 ∧
        (∀ x : ℝ, 0 < x → x < m → 0 < deriv v x) ∧
        ∀ x : ℝ, m < x → deriv v x < 0 := by
  let : IsProbabilityMeasure exponentials := exp_prob
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp size
  let r := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have ri : i ∉ insert j r := by simp [r,ne]
  have rj : j ∉ r := notMem_erase _ _
  have e : insert i (insert j r) = s := by
    unfold r
    rw [insert_erase hj',insert_erase hi]
  have hr : ∀ k ∈ r, 0 ≤ a k :=
    fun k hk => (ha k (mem_erase.mp (mem_erase.mp hk).2).2).le
  have hr' : ∀ k ∈ insert j r, 0 ≤ a k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact (ha _ hj).le
    · exact hr k h
  obtain ⟨f,hf,he⟩ := good_rep hr
  let h := sm (a j) f
  let g := sm (a i) h
  have ai := ha i hi
  have aj := ha j hj
  have rep (t : ℝ) (ht : 0 ≤ t) : F s a t = g t := by
    rw [← e]
    exact AHT.extend ri hr' ai (AHT.extend rj hr aj he) t ht
  have hd : Differentiable ℝ h := fun t => (dsm aj hf.cont t).differentiableAt
  have dg : Differentiable ℝ g := fun t => (dsm ai hd.continuous t).differentiableAt
  have sh : Shape (deriv g) := (hf.next aj).density ai
  have dh : Continuous (deriv h) := (hf.density aj).diff.continuous
  have dv : deriv g = sm (a i) (deriv h) := derivative_sm ai hd dh (by simp [h])
  have v0 : deriv g 0 = 0 := by rw [dv,sm_zero]
  have cv : Continuous (deriv (deriv g)) := by
    rw [dv,show deriv (sm (a i) (deriv h)) = flux (a i) (deriv h) from
      funext fun t => (dsm ai dh t).deriv]
    exact cflux ai dh
  refine ⟨deriv g,sh.diff,v0,?_,?_,sh.mode dg (by simp [g]) v0 cv ?_ ?_⟩
  · intro t ht
    have loc : F s a =ᶠ[𝓝 t] g := by
      filter_upwards [lt_mem_nhds ht] with u hu using rep u hu.le
    have d := (dg t).hasDerivAt.congr_of_eventuallyEq loc
    have mono : Monotone (F s a) := fun _ _ hle =>
      measureReal_mono (fun _ hω => le_trans hω hle)
    exact ⟨d,by rw [← d.deriv]; exact mono.deriv_nonneg⟩
  · intro l u hl hlu
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun t _ => (dg t).hasDerivAt)
      (sh.diff.continuous.intervalIntegrable _ _),← rep u (hl.trans hlu),← rep l hl]
    have sub : {ω | total s a ω ≤ l} ⊆ {ω | total s a ω ≤ u} := fun _ hω => le_trans hω hlu
    unfold F
    rw [← measureReal_sdiff sub (measurableSet_le (by unfold total; fun_prop) measurable_const)
      (measure_ne_top exponentials _)]
    congr 1
    ext ω
    simp [and_comm]
  · obtain ⟨t,ht,p⟩ := positive_F s a
    exact ⟨t,ht,by rwa [← rep t ht.le]⟩
  · intro t ht
    rw [← rep t ht]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end Mixing.AHT
