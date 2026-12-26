module

public import Mixing.SharpKemeny

@[expose] public section

noncomputable section
open Finset
namespace Mixing

def level (k : ℕ) := tk k / (k:ℝ)

theorem tail_strict (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tailPart k b < tailPart k a := by
  cases k with
  | zero => omega
  | succ n =>
    have cont : Continuous (tailPart (n+1)) := by unfold tailPart seriesPart; fun_prop
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope _ _ hab cont.continuousOn
      (fun z _ => AHT.dtail n z)
    have pc := ha.trans_lt hc.1
    have q : -Real.exp (-c)*c^n/(n.factorial : ℝ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
        (by positivity)) (by positivity)
    rw [e,div_lt_iff₀ (sub_pos.mpr hab),zero_mul,sub_neg] at q
    exact q

theorem S_strict (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    S k b < S k a := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [S,S,sum_tail _ _ (mul_nonneg pk.le (ha.trans hab.le)),sum_tail _ _ (mul_nonneg pk.le ha)]
  exact tail_strict k hk (mul_nonneg pk.le ha) (mul_lt_mul_of_pos_left hab pk)

theorem invE_mem : 0 < invE ∧ invE < 1 := by
  rw [← Bridge.inv]
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by norm_num)⟩

theorem gamma_scaled (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    0 < gamma k ε / k ∧ S k (gamma k ε / k) = ε := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have h := gamma_spec k hk ε he hu
  refine ⟨div_pos h.1 pk,?_⟩
  rw [S,mul_div_cancel₀ _ pk.ne']
  exact h.2

theorem S_cut (k : ℕ) (hk : 1 ≤ k) {ε x : ℝ}
    (he : 0 < ε) (hu : ε < 1) (hx : 0 ≤ x) :
    S k x ≤ ε ↔ gamma k ε / k ≤ x := by
  obtain ⟨hp,h⟩ := gamma_scaled k hk he hu
  constructor
  · intro e
    by_contra! bad
    exact (S_strict k hk hx bad).not_ge (e.trans_eq h.symm)
  · intro e
    rcases e.eq_or_lt with rfl|lt
    · exact h.le
    · exact (S_strict k hk hp.le lt).le.trans_eq h

theorem level_spec (k : ℕ) (hk : 1 ≤ k) : 0 < level k ∧ S k (level k) = invE :=
  gamma_scaled k hk invE_mem.1 invE_mem.2

theorem level_cut (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    S k x ≤ invE ↔ level k ≤ x := S_cut k hk invE_mem.1 invE_mem.2 hx

theorem level_one : level 1 = 1 := by
  have e : S 1 1 = invE := by rw [erlang_formula 1 le_rfl 1 zero_le_one,← Bridge.inv]; simp
  refine le_antisymm ((level_cut _ le_rfl zero_le_one).mp e.le) ?_
  by_contra! lt
  have h := level_spec 1 le_rfl
  exact (S_strict _ le_rfl h.1.le lt).ne (e.trans h.2.symm)
end Mixing

