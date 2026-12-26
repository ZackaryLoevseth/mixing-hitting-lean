module

public import Mixing.PathPeaks

@[expose] public section

noncomputable section
namespace Mixing
open PathData

set_option maxHeartbeats 800000 in
theorem theorem_1_7 : Theorem_1_7 := by
  have half : (1/2:ℝ) ∈ probs := ⟨by norm_num,le_rfl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx hu
    obtain ⟨C,r,δ,n,ct,_,_,h,_⟩ := perturb (Y := 0) (Z := 0) half hx le_rfl (by linarith)
    refine ⟨C,n,?_⟩
    rw [ct,mul_one]
    have w := (h rfl).1
    rw [show decayAt x (1/2*(1-1/2)) = Real.exp (-4*x) by unfold decayAt; congr 1; ring,
      show pertTime x 0 0 r δ = x by simp [pertTime]] at w
    exact w
  · intro x hx hu
    obtain ⟨C,r,δ,n,ct,_,_,_,h⟩ := perturb (Y := 0) (Z := 0) half hx zero_le_one (by linarith)
    refine ⟨C,n,?_⟩
    rw [ct,mul_one]
    have w := h rfl
    rw [show decayAt x (1/2*(1-1/2)) = Real.exp (-4*x) by unfold decayAt; congr 1; ring,
      show pertTime x 0 0 r δ = x by simp [pertTime]] at w
    exact w
  · intro x hx hu
    obtain ⟨p,hp,lt,e,_⟩ := rootH hx hu
    have a := hp.1
    have b : 0 < 1-p := by linarith
    have good : 0 < 1-0*p-2*(1-p)*x-2*(x*(1-p)^2)/p := by
      field_simp
      nlinarith
    obtain ⟨C,r,δ,n,_,_,m,h,_⟩ := perturb (Z := x) hp (by positivity) le_rfl good
    refine ⟨C,n,(peaksH hx hp e).2.trans_lt ?_⟩
    rw [m]
    have w := (h rfl).2
    unfold pertTime at w
    exact w.trans_eq (congrArg C.d (by ring))
  · intro x hx hu
    have sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    obtain ⟨p,hp,lt,e,g⟩ := rootH hx (by unfold ah at hu; nlinarith)
    have a := hp.1
    have b : 0 < 1-p := by linarith
    have good : 0 < 1-0*p-x-2*(x*(1-p))/p := by
      field_simp
      have u : 0 < 1-2*p-x := by
        apply pos_of_mul_pos_right _ b.le
        linarith [g hu]
      linarith [mul_pos a u]
    obtain ⟨C,r,δ,n,_,ch,_,h,_⟩ := perturb (Z := 0) hp (by positivity) le_rfl good
    refine ⟨C,n,(peaksH hx hp e).1.trans_lt ?_⟩
    rw [ch]
    have w := (h rfl).2
    unfold pertTime at w
    exact w.trans_eq (congrArg C.d (by ring))
  · intro x hx hu
    obtain ⟨p,hp,e,g⟩ := rootT hx hu
    have a := hp.1
    have good : 0 < 1-0*p-0-2*x/p := by
      field_simp
      rw [zero_mul]
      apply pos_of_mul_pos_right _ (show 0 ≤ 1-2*p by linarith [hp.2])
      linarith [mul_pos a g]
    obtain ⟨C,r,δ,n,ct,_,_,h,_⟩ := perturb (Z := 0) hp hx le_rfl good
    refine ⟨C,n,(peaksT hx hp e).trans_lt ?_⟩
    simpa only [ct,pertTime,zero_mul,add_zero,mul_one] using (h rfl).2
end Mixing
