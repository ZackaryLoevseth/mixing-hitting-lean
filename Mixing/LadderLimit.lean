module

public import Mixing.LimitTime

@[expose] public section

noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.Operator Topology
namespace Mixing.Ladder
variable {m : ℕ} (r : ℕ → ℝ)

def prob (i : State m) (t : ℝ) := NormedSpace.exp (t • generator m r 0) i 0

theorem dprob (i : State m) (t : ℝ) :
    HasDerivAt (prob r i)
      ((generator m r 0 * NormedSpace.exp (t • generator m r 0)) i 0) t := by
  let L := (Matrix.entryLinearMap ℝ ℝ i (0 : State m)).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (generator m r 0) t)

theorem prob_base (m : ℕ) (t : ℝ) : prob r (0 : State m) t = 1 := by
  have h (s : ℝ) : HasDerivAt (prob r (0 : State m)) 0 s := by
    have e := dprob r (0 : State m) s
    rw [act_zero] at e
    exact e
  exact (is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt) (fun z => (h z).deriv)
    t 0).trans (by simp [prob,NormedSpace.exp_zero])

theorem prob_block (i : State m) (hr : ∀ j, 1 ≤ j → j ≤ i.val → r j = 1) :
    prob r i = AHT.block 1 i.val := by
  induction i using Fin.induction with
  | zero => exact funext (prob_base r m)
  | succ i ih =>
    have e : prob r i.castSucc = AHT.block 1 i.val :=
      ih fun j hj hu => hr j hj (le_trans hu (Nat.le_succ i.val))
    rw [Fin.val_succ,AHT.block,← e]
    symm
    apply AHT.sm_unique one_pos
      (continuous_iff_continuousAt.mpr fun t => (dprob r i.castSucc t).continuousAt)
    · simp [prob,NormedSpace.exp_zero]
    intro t
    have h := dprob r i.succ t
    rw [act_step,hr (i.val+1) (by omega) le_rfl,one_mul] at h
    rw [div_one]
    exact h

def difference (i : State m) (x p : ℝ) :=
  law m p 0 - NormedSpace.exp ((x * time m r p) • generator m r p) i 0

theorem continuous_diff (hr : ∀ l, 0 < r l) (i : State m) (x : ℝ) :
    ContinuousAt (difference r i x) 0 := by
  have he : ContinuousAt (fun p => NormedSpace.exp ((x*time m r p) • generator m r p)) 0 :=
    NormedSpace.exp_continuous.continuousAt.comp
      ((continuousAt_const.mul (time_cont r hr m)).smul (cont_gen m r).continuousAt)
  let L := (Matrix.entryLinearMap ℝ ℝ i (0 : State m)).toContinuousLinearMap
  exact (cont_law m).sub (L.continuous.continuousAt.comp he)

theorem difference_zero (hr : ∀ l, 0 < r l) (i : State m)
    (hstep : ∀ j, 1 ≤ j → j ≤ i.val → r j = 1) (x : ℝ) (hx : 0 < x) :
    difference r i x 0 = tailPart i.val (x * ∑ l ∈ range m, 1 / r (l+1)) := by
  have hx' := mul_nonneg hx.le (sum_nonneg (s := range m) (fun l _ => (one_div_pos.mpr (hr (l+1))).le))
  rw [difference,time_zero r hr]
  change law m 0 0 - prob r i _ = _
  rw [prob_block r i hstep,AHT.block_formula one_pos _ hx',div_one]
  simp [law,norm_zero,weight]

theorem witness (hm : 1 ≤ m) (hr : ∀ l, 0 < r l) (i : State m)
    (hstep : ∀ j, 1 ≤ j → j ≤ i.val → r j = 1) (x : ℝ) (hx : 0 < x) (z : ℝ)
    (hz : z < tailPart i.val (x * ∑ l ∈ range m, 1 / r (l+1))) :
    ∃ C : Chain, C.n = m+1 ∧ z < C.d (x*C.tau) := by
  rw [← difference_zero r hr i hstep x hx] at hz
  have e : ∀ᶠ p in 𝓝[>] (0 : ℝ), z < difference r i x p :=
    ((continuous_diff r hr i x).tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz)
  obtain ⟨p,hz',hp⟩ := (e.and (show ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p from self_mem_nhdsWithin)).exists
  let C := chain hm hr (show 0 < p from hp)
  have eq : C.tau = time m r p := C.tau_trace (0 : State m)
  refine ⟨C,Fintype.card_fin _,?_⟩
  rw [eq]
  exact hz'.trans_le (C.d_point _ i (0 : State m))
end Mixing.Ladder

