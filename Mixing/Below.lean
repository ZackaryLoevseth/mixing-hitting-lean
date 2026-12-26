module

public import Mixing.Thresholds

@[expose] public section

noncomputable section
open Finset
namespace Mixing
open PathData

theorem sep_upper_all (C : Chain) {x : ℝ} (hx : 0 < x) :
    C.sep (x*C.T) ≤ 1/(4*Real.exp 1*x) := by
  have ht := C.times.pos
  let a := 1/(Real.exp 1*x*C.T)
  have ha : 0 < a := by unfold a; positivity
  have bound (j : C.V) : C.l j * C.q (x*C.T) j ≤ a := by
    have u : C.l j*(x*C.T) ≤ Real.exp (C.l j*(x*C.T)-1) := by
      linarith [Real.add_one_le_exp (C.l j*(x*C.T)-1)]
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at u
    unfold Chain.q a
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
    field_simp
    simpa only [mul_assoc] using u
  refine ciSup_le fun i => ciSup_le fun k => ?_
  rw [C.kernel]
  have e : -4 * C.synth (fun j => C.q (x*C.T) j * C.f j i) k ≤ a*C.T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.times.commute i k) ha.le)
    rw [← C.greenFacts.commute,Chain.synth,mul_sum,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have pos : 0 ≤ C.q (x*C.T) j := (Real.exp_pos _).le
    calc
      _ ≤ C.q (x*C.T) j * (C.f j i - C.f j k)^2 := by
        linarith only [mul_nonneg pos (sq_nonneg (C.f j i+C.f j k))]
      _ ≤ _ := by
        rw [← mul_div_assoc,le_div_iff₀ (C.modeFacts.pos j hj)]
        linarith only [mul_le_mul_of_nonneg_right (bound j) (sq_nonneg (C.f j i-C.f j k))]
  rw [show a*C.T = 4*(1/(4*Real.exp 1*x)) by unfold a; field_simp] at e
  linarith

theorem sep_lower_path {x : ℝ} (hx : 0 < x) (hu : x < 1/4) :
    ∃ C : Chain, C.n = 3 ∧ C.T = 1 ∧
      1/(4*Real.exp 1*x) * (1-(1-4*x)*Real.exp (-4*x/(1-4*x))) ≤ C.sep (x*C.T) := by
  let b := 1-4*x
  have hb : 0 < b := by unfold b; linarith
  have ap : 0 < 2*x := by positivity
  have r : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨C,n,i,j,k,D⟩ := path_exists ap hb ap r r (by unfold b; ring) (by norm_num)
  have h := (D.endpoints hx (mul_pos hx hb) (by unfold b; nlinarith)
    (by unfold b; ring) (by ring) x).1
  refine ⟨C,n,D.commute,?_⟩
  rw [D.commute,mul_one]
  refine le_trans (b := 1-C.P x i k/C.pi k) ?_
    ((Chain.at_sup (fun y => 1-C.P x i y/C.pi y) k).trans
      (Chain.at_sup (fun z => ⨆ y, 1-C.P x z y/C.pi y) i))
  rw [D.pc,h]
  apply le_of_eq
  unfold intercept decayAt
  rw [show -x/x = -1 by field_simp,show -x/(x*b) = -1+(-4*x/b) by
    field_simp; unfold b; ring,Real.exp_add,Real.exp_neg,
    show x-x*b = 4*x^2 by unfold b; ring]
  change 1/(4*Real.exp 1*x) * (1-b*Real.exp (-4*x/b)) = _
  field_simp
 
theorem proposition_7_1 : Proposition_7_1 := by
  intro x hx hu
  refine ⟨fun C => sep_upper_all C hx,fun η hη => ?_⟩
  obtain ⟨C,_,_,h⟩ := sep_lower_path hx hu
  exact ⟨C,(sub_lt_self _ hη).trans_le h⟩

end Mixing
