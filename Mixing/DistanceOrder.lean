module

public import Mixing.StrictErlang

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

theorem at_sup {ι : Type} [Fintype ι] (g : ι → ℝ) (i : ι) : g i ≤ ⨆ j, g j :=
  le_ciSup (Set.finite_range _).bddAbove i

theorem tv_event (u v : C.V → ℝ) (A : Finset C.V) :
    |∑ z ∈ A, u z - ∑ z ∈ A, v z| ≤ C.tv u v :=
  at_sup (fun B : Finset C.V => |∑ z ∈ B, u z - ∑ z ∈ B, v z|) A

theorem row_mass (t : ℝ) (x : C.V) : ∑ y, C.P t x y = 1 := by
  have h := C.R.E_add (fun _ => 1) (C.synth (fun j => C.q t j * C.f j x))
  rw [C.expansion.mean,C.R.E_const,add_zero] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun y _ => ?_
  exact ((div_eq_iff (C.R.pi_pos y).ne').mp (C.kernel t x y)).trans (mul_comm _ _)

theorem stationary (t : ℝ) (x : C.V) : ∑ y, C.pi y * C.P t y x = C.pi x := by
  calc
    _ = ∑ y, C.pi x * C.P t x y := by
      refine sum_congr rfl fun y _ => ?_
      have h : C.P t y x / C.pi x = C.P t x y / C.pi y := by
        rw [C.kernel,C.kernel]
        exact congrArg (1+·) (sum_congr rfl fun j _ => by ring)
      have e := (div_eq_div_iff (C.R.pi_pos x).ne' (C.R.pi_pos y).ne').mp h
      exact (mul_comm _ _).trans (e.trans (mul_comm _ _))
    _ = _ := by rw [← mul_sum,C.row_mass,mul_one]

theorem d_dbar (t : ℝ) : C.d t ≤ C.dbar t := by
  refine ciSup_le fun x => ciSup_le fun A => ?_
  let f := fun y => (∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.P t y z
  have he : C.R.E f = (∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.pi z := by
    unfold f
    rw [C.R.E_sub,C.R.E_const]
    unfold Coal.Rev.E
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [C.stationary]
  have bound (y : C.V) : |f y| ≤ C.dbar t := by
    exact (C.tv_event (C.P t x) (C.P t y) A).trans
      ((at_sup (fun w => C.tv (C.P t x) (C.P t w)) y).trans
        (at_sup (fun u => ⨆ w, C.tv (C.P t u) (C.P t w)) x))
  rw [← he]
  apply le_trans (b := C.R.E fun y => |f y|)
  · unfold Coal.Rev.E
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun y _ => by rw [abs_mul,abs_of_pos (C.R.pi_pos _)]
  · exact (C.R.E_mono bound).trans_eq (C.R.E_const _)

theorem dbar_sep (t : ℝ) : C.dbar t ≤ C.sep t := by
  let h := fun x y => C.P t x y - (1-C.sep t)*C.pi y
  have pos (x y : C.V) : 0 ≤ h x y := by
    have e : 1 - C.P t x y / C.pi y ≤ C.sep t :=
      (at_sup (fun z => 1-C.P t x z/C.pi z) y).trans (at_sup (fun u => ⨆ z, 1-C.P t u z/C.pi z) x)
    exact sub_nonneg.mpr ((le_div_iff₀ (C.R.pi_pos _)).mp (by linarith))
  have top (x : C.V) (A : Finset C.V) : ∑ y ∈ A, h x y ≤ C.sep t := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun y _ _ => pos x y)).trans
    unfold h
    rw [sum_sub_distrib,C.row_mass,← mul_sum,C.R.pi_sum]
    exact le_of_eq (by ring)
  refine ciSup_le fun x => ciSup_le fun y => ciSup_le fun A => ?_
  have e : (∑ z ∈ A, C.P t x z) - ∑ z ∈ A, C.P t y z =
      (∑ z ∈ A, h x z) - ∑ z ∈ A, h y z := by
    unfold h
    rw [sum_sub_distrib,sum_sub_distrib]
    ring
  rw [e,abs_le]
  constructor
  · linarith [top y A,show 0 ≤ ∑ z ∈ A, h x z from sum_nonneg fun z _ => pos x z]
  · linarith [top x A,show 0 ≤ ∑ z ∈ A, h y z from sum_nonneg fun z _ => pos y z]

theorem d_point (t : ℝ) (x y : C.V) : C.pi y - C.P t x y ≤ C.d t := by
  have e : |(∑ z ∈ ({y} : Finset C.V), C.P t x z) - ∑ z ∈ ({y} : Finset C.V), C.pi z| ≤ C.d t :=
    (C.tv_event (C.P t x) C.pi {y}).trans (at_sup (fun u => C.tv (C.P t u) C.pi) x)
  simp only [sum_singleton] at e
  exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans e)

theorem all_upper (x : ℝ) (hx : 0 ≤ x) :
    C.d (x*C.tau) ≤ bestS C.n x ∧ C.dbar (x*C.tau) ≤ bestS C.n x ∧
      C.sep (x*C.tau) ≤ bestS C.n x := by
  have ⟨h,g⟩ := bounds_1_4 C _ (mul_nonneg hx C.tau_pos.le)
  rw [mul_div_cancel_right₀ _ C.tau_pos.ne'] at g
  have u := h.trans g
  have v := (C.dbar_sep _).trans u
  exact ⟨(C.d_dbar _).trans v,v,u⟩

end Mixing.Chain

