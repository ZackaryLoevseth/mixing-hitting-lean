module

public import Mixing.SharpKemeny

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Matrix.Norms.Operator
namespace Mixing.Chain
variable (C : Chain)

theorem P_nonnegative {t : ℝ} (ht : 0 ≤ t) (x y : C.V) : 0 ≤ C.P t x y := by
  let : IsProbabilityMeasure exponentials := exp_prob
  have h : spectralTail C t ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have le : 1 - C.P t x y / C.pi y ≤ C.sep t :=
    (at_sup (fun z => 1 - C.P t x z / C.pi z) y).trans
      (at_sup (fun u => ⨆ z, 1 - C.P t u z / C.pi z) x)
  have q : 0 ≤ C.P t x y / C.pi y := by linarith [sep_spectral C t ht]
  simpa using (le_div_iff₀ (C.R.pi_pos y)).mp q

theorem P_add (s t : ℝ) : C.P (s+t) = C.P s * C.P t := by
  unfold P
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl C.Q).smul_left s |>.smul_right t)

theorem d_anti {s t : ℝ} (hst : s ≤ t) : C.d t ≤ C.d s := by
  have e : C.P t = C.P (t-s) * C.P s := by rw [← C.P_add,sub_add_cancel]
  refine ciSup_le fun x => ciSup_le fun A => ?_
  let f := fun z => (∑ y ∈ A, C.P s z y) - ∑ y ∈ A, C.pi y
  have eq : (∑ y ∈ A,C.P t x y) - ∑ y ∈ A,C.pi y = ∑ z,C.P (t-s) x z * f z := by
    rw [e]
    simp only [Matrix.mul_apply,f,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,C.row_mass,one_mul,sum_comm]
    simp only [Finset.mul_sum]
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z,C.P (t-s) x z * C.d s := by
      refine sum_le_sum fun z _ => ?_
      have hp := C.P_nonnegative (sub_nonneg.mpr hst) x z
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left ((C.tv_event (C.P s z) C.pi A).trans
        (at_sup (fun w => C.tv (C.P s w) C.pi) z)) hp
    _ = _ := by rw [← sum_mul,C.row_mass,one_mul]

theorem sep_closed (ε : ℝ) : IsClosed (mixingSet C.sep ε) := by
  let S := fun x y : C.V => {t : ℝ | 1-C.P t x y/C.pi y ≤ ε}
  have e : mixingSet C.sep ε = Set.Ici 0 ∩ ⋂ x, ⋂ y, S x y := by
    ext t
    simp only [mixingSet,S,Set.mem_ofPred,Set.mem_inter_iff,Set.mem_Ici,Set.mem_iInter,
      sep,ciSup_le_iff (Set.finite_range _).bddAbove]
  rw [e]
  refine isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
  exact isClosed_le (continuous_const.sub ((C.transition_continuous x y).div_const _)) continuous_const

theorem dbar_closed (ε : ℝ) : IsClosed (mixingSet C.dbar ε) := by
  let S := fun (x y : C.V) (A : Finset C.V) =>
    {t : ℝ | |∑ z ∈ A, C.P t x z - ∑ z ∈ A, C.P t y z| ≤ ε}
  have eq : mixingSet C.dbar ε = Set.Ici 0 ∩ ⋂ x, ⋂ y, ⋂ A, S x y A := by
    ext t
    simp only [mixingSet,S,Set.mem_ofPred,Set.mem_inter_iff,Set.mem_Ici,Set.mem_iInter,
      dbar,tv,ciSup_le_iff (Set.finite_range _).bddAbove]
  rw [eq]
  refine isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun A => ?_)
  exact isClosed_le ((continuous_finsetSum _ fun z _ => C.transition_continuous x z).sub
    (continuous_finsetSum _ fun z _ => C.transition_continuous y z)).abs continuous_const

end Mixing.Chain

