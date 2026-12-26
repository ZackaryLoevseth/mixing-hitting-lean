module

public import Mixing.BlockLaw

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Mixing.AHT

def ink (n j : ℕ) (x c z : ℝ) := z^j * (x-z)^n * Real.exp (-c*z)
def moment (n j : ℕ) (x c : ℝ) := ∫ z in (0:ℝ)..x, ink n j x c z

theorem ink_cont (n j : ℕ) (x c : ℝ) : Continuous (ink n j x c) := by
  unfold ink
  fun_prop

theorem moment_pos (n j : ℕ) {x : ℝ} (hx : 0 < x) (c : ℝ) : 0 < moment n j x c := by
  apply intervalIntegral.integral_pos hx (ink_cont n j x c).continuousOn
  · intro z hz
    have h := sub_nonneg.mpr hz.2
    have hz' := hz.1
    unfold ink
    positivity
  · refine ⟨x/2,⟨by linarith,by linarith⟩,?_⟩
    have h : 0 < x-x/2 := by linarith
    unfold ink
    positivity

theorem dmoment (n j : ℕ) (x c : ℝ) :
    HasDerivAt (moment n j x) (-moment n (j+1) x c) c := by
  let I := Set.Icc (c-1) (c+1)
  have hc : I ∈ 𝓝 c := Icc_mem_nhds (by linarith) (by linarith)
  have h (z y : ℝ) : HasDerivAt (fun d => ink n j x d z) (-ink n (j+1) x y z) y := by
    convert ((((hasDerivAt_id' y).neg.mul_const z).exp).const_mul (z^j*(x-z)^n)) using 1
    · rfl
    simp only [ink,Pi.neg_apply,pow_succ]
    ring
  have cont : Continuous (fun p : ℝ × ℝ => ‖-ink n (j+1) x p.1 p.2‖) := by unfold ink; fun_prop
  have hK : IsCompact (I ×ˢ Set.uIcc 0 x) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M,hM⟩ := hK.bddAbove_image cont.continuousOn
  have q := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := x) (F := ink n j x) (F' := fun d z => -ink n (j+1) x d z) (bound := fun _ => M)
    hc (Eventually.of_forall fun d => (ink_cont n j x d).aestronglyMeasurable)
    ((ink_cont n j x c).intervalIntegrable 0 x)
    (ink_cont n (j+1) x c).neg.aestronglyMeasurable
    (ae_of_all _ fun z hz d hd => hM ⟨(d,z),⟨hd,Set.uIoc_subset_uIcc hz⟩,rfl⟩)
    intervalIntegrable_const (ae_of_all _ fun z _ d _ => h z d)
  rw [intervalIntegral.integral_neg] at q
  exact q.2

theorem moment_base (n : ℕ) (x c : ℝ) :
    (n+1+c*x) * moment n 0 x c - c * moment n 1 x c = x^(n+1) := by
  let p := fun z => (x-z)^(n+1)*Real.exp (-c*z)
  let q := fun z => c*ink n 1 x c z - (n+1+c*x) * ink n 0 x c z
  have d (z : ℝ) : HasDerivAt p (q z) z := by
    convert (((hasDerivAt_id' z).const_sub x).pow (n+1)).mul
      (((hasDerivAt_id' z).const_mul (-c)).exp) using 1
    simp only [q,ink,Pi.mul_apply,Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_zero,pow_succ]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun z _ => d z) (by apply Continuous.intervalIntegrable; unfold q ink; fun_prop)
  unfold q p at e
  rw [intervalIntegral.integral_sub
      (((ink_cont n 1 x c).const_mul c).intervalIntegrable _ _)
      (((ink_cont n 0 x c).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,mul_zero,
    Real.exp_zero,mul_one,zero_sub] at e
  unfold moment
  linarith

theorem moment_rec (n j : ℕ) (x c : ℝ) :
    (j+1:ℝ)*x*moment n j x c - (j+n+2+c*x)*moment n (j+1) x c +
      c*moment n (j+2) x c = 0 := by
  let p := fun z => z^(j+1)*(x-z)^(n+1)*Real.exp (-c*z)
  let q := fun z => (j+1:ℝ)*x*ink n j x c z - (j+n+2+c*x)*ink n (j+1) x c z +
    c*ink n (j+2) x c z
  have d (z : ℝ) : HasDerivAt p (q z) z := by
    convert (((hasDerivAt_id' z).pow (j+1)).mul
      (((hasDerivAt_id' z).const_sub x).pow (n+1))).mul
      (((hasDerivAt_id' z).const_mul (-c)).exp) using 1
    simp only [q,ink,Pi.mul_apply,Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun z _ => d z) (by apply Continuous.intervalIntegrable; unfold q ink; fun_prop)
  unfold q p at e
  rw [intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; unfold ink; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold ink; fun_prop),
    intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; unfold ink; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold ink; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  simpa [moment] using e

end Mixing.AHT

