module

public import Mixing.Numerical
public import Mixing.OptimalTau

@[expose] public section

noncomputable section
namespace Mixing

theorem ranking : level 1 < level 2 ∧ level 2 < level 3 ∧ level 3 < level 4 := by
  refine ⟨level_one.trans_lt above_2,below_2.trans above_3,below_3.trans ?_⟩
  exact lt_trans (by norm_num : (1.0879:ℝ) < 1.0879981719) above_4

theorem tail_index {k : ℕ} (hk : 11 ≤ k) :
    S (k+1) (level 4) < S k (level 4) := by
  cases k with
  | zero => omega
  | succ n =>
    apply AHT.S_decrease n
    have hn : (10:ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
    have h : AHT.last n ≤ 1/12 := by
      unfold AHT.last
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [above_4]

theorem levels_max (k : ℕ) (hk : 1 ≤ k) : level k ≤ level 4 := by
  have q : 1.0879 < level 4 := by linarith [above_4]
  have hc := (level_spec 4 (by decide)).1.le
  by_cases h : k ≤ 11
  · interval_cases k
    · rw [level_one]; linarith
    · exact (below_2.trans (by linarith : (1.08:ℝ) < level 4)).le
    · exact (below_3.trans q).le
    · exact le_rfl
    · exact (below_5.trans q).le
    · exact (below_6.trans q).le
    · exact (below_7.trans q).le
    · exact (below_8.trans q).le
    · exact (below_9.trans q).le
    · exact (below_10.trans q).le
    · exact (below_11.trans q).le
  · have aux : ∀ j : ℕ, 11 ≤ j → S j (level 4) ≤ invE := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact (level_cut 11 (by decide) hc).mpr (below_11.trans q).le
      | succ n hn ih => exact (tail_index hn).le.trans ih
    exact (level_cut _ hk hc).mp (aux _ (by omega))

theorem fixed_optimal (n : ℕ) (hn : 2 ≤ n) :
    bothOptimal (fun C => C.n = n) (fixedN n) := by
  obtain ⟨r,s,t⟩ := ranking
  by_cases h : n ≤ 4
  · interval_cases n
    · rw [show fixedN 2 = level 1 by simp [fixedN,level_one]]
      apply optimal_pair (fun m => m = 2) (level_spec 1 le_rfl).1
      · intro m hm eq k hk hu
        rw [show k = 1 by omega]
      · exact ⟨2,le_rfl,rfl,1,le_rfl,by decide,rfl⟩
    · rw [show fixedN 3 = level 2 by norm_num [fixedN,level]]
      apply optimal_pair (fun m => m = 3) (level_spec 2 (by decide)).1
      · intro m hm eq k hk hu
        have : k ≤ 2 := by omega
        interval_cases k
        · exact r.le
        · exact le_rfl
      · exact ⟨3,by decide,rfl,2,by decide,by decide,rfl⟩
    · rw [show fixedN 4 = level 3 by norm_num [fixedN,level]]
      apply optimal_pair (fun m => m = 4) (level_spec 3 (by decide)).1
      · intro m hm eq k hk hu
        have : k ≤ 3 := by omega
        interval_cases k
        · exact (r.trans s).le
        · exact s.le
        · exact le_rfl
      · exact ⟨4,by decide,rfl,3,by decide,by decide,rfl⟩
  rw [show fixedN n = level 4 by simp [fixedN,level,show n ≠ 2 by omega,
    show n ≠ 3 by omega,show n ≠ 4 by omega]]
  exact optimal_pair (fun m => m = n) (level_spec 4 (by decide)).1
    (fun _ _ _ k hk _ => levels_max k hk) ⟨n,hn,rfl,4,by decide,by omega,rfl⟩

theorem theorem_1_2 : Theorem_1_2 := by
  have h := optimal_pair (fun _ => True) (level_spec 4 (by decide)).1
    (fun _ _ _ k hk _ => levels_max k hk) ⟨5,by decide,trivial,4,by decide,by decide,rfl⟩
  have eq : tk 4 / 4 = level 4 := by norm_num [level]
  unfold Theorem_1_2
  rw [eq]
  exact ⟨h,above_4,below_4,fixed_optimal⟩
end Mixing

