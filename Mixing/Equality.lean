module

public import Mixing.PeakAttain

@[expose] public section

noncomputable section
namespace Mixing

theorem ah_pos : 0 < ah := by
  unfold ah
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

theorem aT_pos : 0 < aT := by
  unfold aT
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem equality_two : EqualityTwo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t ht
    have tp : 0 < t := ht
    obtain ⟨p,hp,att⟩ := (peak_profiles tp hz).1
    have pp : 0 < p := hp.1
    have py : 0 < 1-p := by linarith [hp.2]
    obtain ⟨C,hC⟩ := two_exists p hp ((1-p)/(p*z)) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun h => h.elim, M.trans ?_, u.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      rw [← att, uM]
      congr 2 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := ht
    obtain ⟨p,hp,att⟩ := (peak_profiles tp hz).2.1
    have pp : 0 < p := hp.1
    have py : 0 < 1-p := by linarith [hp.2]
    obtain ⟨C,hC⟩ := two_exists p hp (1/(p*z)) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun h => h.elim, H.trans ?_, u.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      rw [← att, uh]
      congr 2 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := ht
    obtain ⟨p,hp,att⟩ := (peak_profiles tp hz).2.2.1
    have pp : 0 < p := hp.1
    have py : 0 < 1-p := by linarith [hp.2]
    obtain ⟨C,hC⟩ := two_exists p hp (1/(p*(1-p)*z)) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun h => h.elim, T.trans ?_, u.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      rw [← att, uT]
      congr 2 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := by linarith
    obtain ⟨C,hC⟩ := two_exists (1/2) ⟨by norm_num, le_rfl⟩ (4/z) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun _ => rfl, T.trans ?_, sep.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      congr 1 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := by linarith
    obtain ⟨C,hC⟩ := two_exists (1/2) ⟨by norm_num, le_rfl⟩ (4/z) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun _ => rfl, T.trans ?_, bar.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      congr 1 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := by linarith
    obtain ⟨C,hC⟩ := two_exists (1/2) ⟨by norm_num, le_rfl⟩ (1/z) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun _ => rfl, M.trans ?_, d.trans ?_⟩
    · field_simp
      <;> ring
    · congr 2 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := (mul_pos ah_pos hz).trans_le ht
    obtain ⟨p,hp,att⟩ := (peak_profiles tp hz).2.2.2.1
    have pp : 0 < p := hp.1
    have py : 0 < 1-p := by linarith [hp.2]
    obtain ⟨C,hC⟩ := two_exists p hp (1/(p*z)) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun h => h.elim, H.trans ?_, d.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      rw [← att, dh]
      congr 2 <;> field_simp <;> ring
  · intro z hz t ht
    have tp : 0 < t := (mul_pos aT_pos hz).trans_le ht
    obtain ⟨p,hp,att⟩ := (peak_profiles tp hz).2.2.2.2
    have pp : 0 < p := hp.1
    have py : 0 < 1-p := by linarith [hp.2]
    obtain ⟨C,hC⟩ := two_exists p hp (1/(p*(1-p)*z)) (by positivity)
    obtain ⟨_,M,H,T,_,dist⟩ := two_state_formula.2 _ _ _ hC
    obtain ⟨d,bar,sep,u⟩ := dist t tp.le
    refine ⟨C, _, _, hC, fun h => h.elim, T.trans ?_, d.trans ?_⟩
    · field_simp
      <;> ring
    · dsimp only
      rw [← att, dT]
      congr 2 <;> field_simp <;> ring
end Mixing

