module

public import Mixing.Erlang

@[expose] public section

noncomputable section
open Finset Filter Topology
namespace Mixing

theorem tail_limit (k : ℕ) : Tendsto (tailPart k) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun t => Real.exp (-t) * (t^j / (j.factorial : ℝ))) atTop
      (𝓝 0) := by
    rw [show (fun t : ℝ => Real.exp (-t) * (t^j / (j.factorial : ℝ))) =
        fun t => t^j * Real.exp (-t) / (j.factorial : ℝ) by funext t; ring]
    simpa only [zero_div] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial : ℝ)
  have hs := tendsto_finsetSum (range k) (fun j _ => h j)
  unfold tailPart seriesPart
  simpa only [← mul_sum, sum_const_zero] using hs

theorem tail_zero (k : ℕ) (hk : 1 ≤ k) : tailPart k 0 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold tailPart seriesPart
    rw [sum_range_succ']
    simp

theorem gamma_least (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    IsLeast {t : ℝ | 0 ≤ t ∧ tailPart k t ≤ ε} (gamma k ε) := by
  have eq : {t : ℝ | 0 ≤ t ∧ exponentials.real {ω | t < GammaSum k ω} ≤ ε} =
      {t : ℝ | 0 ≤ t ∧ tailPart k t ≤ ε} := by
    ext t
    by_cases h : 0 ≤ t
    · simp only [Set.mem_ofPred, sum_tail k t h]
    · simp [h]
  unfold gamma
  rw [eq]
  have cont : Continuous (tailPart k) := by unfold tailPart seriesPart; fun_prop
  have cl : IsClosed {t : ℝ | 0 ≤ t ∧ tailPart k t ≤ ε} :=
    isClosed_Ici.inter (isClosed_le cont continuous_const)
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tail_limit k).eventually (gt_mem_nhds he))).exists
  exact cl.isLeast_csInf ⟨t,ht,le_of_lt h⟩ ⟨0,fun _ hx => hx.1⟩

theorem gamma_spec : GammaSpec := by
  intro k hk ε he he'
  obtain ⟨⟨hg,hv⟩,least⟩ := gamma_least k ε he
  have zero := tail_zero k hk
  have gp : 0 < gamma k ε := lt_of_le_of_ne hg (by intro h; rw [← h,zero] at hv; linarith)
  refine ⟨gp, ?_⟩
  rw [sum_tail _ _ hg]
  refine le_antisymm hv ?_
  by_contra! bad
  let c := (ε + tailPart k (gamma k ε))/2
  have cont : Continuous (tailPart k) := by unfold tailPart seriesPart; fun_prop
  have hc : c ∈ Set.Icc (tailPart k (gamma k ε)) (tailPart k 0) := by
    unfold c
    constructor <;> linarith
  obtain ⟨t,⟨ht,le⟩,e⟩ := intermediate_value_Icc' hg cont.continuousOn hc
  have ge : gamma k ε ≤ t := least (show t ∈ {t : ℝ | 0 ≤ t ∧ tailPart k t ≤ ε}
    from ⟨ht,by unfold c at e; linarith⟩)
  rw [le_antisymm le ge] at e
  unfold c at e
  linarith
end Mixing
