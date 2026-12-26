module

public import Mixing.MixedDerivative

@[expose] public section

noncomputable section
namespace Mixing.AHT

def last (n : ℕ) := 1 / (n+2:ℝ)
def den (n : ℕ) (a : ℝ) := (1-a)^2 + (n+1:ℝ)*a^2
def psi (n : ℕ) (a : ℝ) := a*(1-a)/den n a
variable (n : ℕ) {x a b : ℝ}

theorem last_pos : 0 < last n := by unfold last; positivity
theorem last_lt : last n < 1 := by
  unfold last
  rw [div_lt_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem den_pos (ht : a < 1) : 0 < den n a := by
  have := sub_pos.mpr ht
  unfold den
  positivity

theorem psi_strict (ha : 0 < a) (hab : a < b) (hb : b ≤ last n) :
    psi n a < psi n b := by
  have bu := hb.trans_lt (last_lt n)
  have au := hab.trans bu
  have ba := ha.trans hab
  have eq : b*((n:ℝ)+2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hb
  have ea : a*((n:ℝ)+2) < 1 :=
    (mul_lt_mul_of_pos_right hab (by positivity)).trans_le eq
  have p : (n+1:ℝ)*a*b < (1-a)*(1-b) := by
    calc
      _ < (1-a)*b := mul_lt_mul_of_pos_right (by linarith) ba
      _ ≤ (1-a)*(1-b) := mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
        (sub_nonneg.mpr au.le)
  rw [psi,psi,div_lt_div_iff₀ (den_pos n au) (den_pos n bu)]
  unfold den
  have t := mul_pos (sub_pos.mpr hab) (sub_pos.mpr p)
  linarith only [t]

theorem gap_pos (ha : 0 < a) (hb : a < last n) : 0 < gapB n a := by
  have hu := hb.trans (last_lt n)
  have h : a*((n:ℝ)+2) < 1 := (lt_div_iff₀ (by positivity)).mp hb
  rw [gapB,rateB,sub_pos,div_lt_div_iff₀ (sub_pos.mpr hu) ha]
  linarith

theorem rec₀ (x a : ℝ) :
    x*J n 0 x a - (n+2+gapB n a*x)*J n 1 x a + gapB n a*J n 2 x a = 0 := by
  simpa [J] using moment_rec n 0 x (gapB n a)

theorem zero_moment (ha : 0 < a) (hb : a < last n) (hz : W n x a = 0) :
    J n 2 x a - a*x*J n 1 x a = (x-1)*a*(1-a)*x*J n 0 x a := by
  have e := rec₀ n x a
  have h₁ := sub_eq_zero.mp hz
  rw [h₁] at e ⊢
  apply mul_left_cancel₀ (gap_pos n ha hb).ne'
  calc
    _ = (n+2+gapB n a*x)*(a*x*J n 0 x a) - x*J n 0 x a -
        gapB n a * (a*x*(a*x*J n 0 x a)) := by linarith only [e]
    _ = _ := by
      unfold gapB rateB
      have h := sub_pos.mpr (hb.trans (last_lt n))
      field_simp
      ring

theorem zero_sign (hx : 0 < x) (ha : 0 < a) (hb : a < last n) (hz : W n x a = 0) :
    ∃ m : ℝ, 0 < m ∧ deriv (W n x) a = m * (x-1-psi n a) := by
  have hu := hb.trans (last_lt n)
  have hd := den_pos n hu
  have hs := sub_pos.mpr hu
  have hj : 0 < J n 0 x a := moment_pos n 0 hx _
  refine ⟨x*J n 0 x a*den n a/(a*(1-a)),by positivity,?_⟩
  rw [(dW n x ha hu).deriv,zero_moment n ha hb hz,psi]
  unfold drift
  field_simp
  unfold den
  ring

theorem gap_last : gapB n (last n) = 0 := by
  have h := sub_pos.mpr (last_lt n)
  rw [gapB,rateB,sub_eq_zero,div_eq_div_iff (last_pos n).ne' h.ne',last]
  field_simp
  ring

theorem W_last (x : ℝ) : W n x (last n) = 0 := by
  have e := rec₀ n x (last n)
  rw [gap_last] at e
  unfold W
  generalize J n 0 x (last n) = u at *
  generalize J n 1 x (last n) = v at *
  unfold last
  field_simp
  linarith only [e]

theorem sign_last (hx : 0 < x) :
    ∃ m : ℝ, 0 < m ∧ deriv (W n x) (last n) = m * (x-1-psi n (last n)) := by
  have h₁ := sub_eq_zero.mp (W_last n x)
  have h₂ : 2*x*J n 1 x (last n) - (n+3:ℝ)*J n 2 x (last n) = 0 := by
    have q := moment_rec n 1 x (gapB n (last n))
    unfold J
    rw [gap_last] at q ⊢
    push_cast at q
    linarith only [q]
  have hm : J n 2 x (last n) = (2*x*J n 1 x (last n))/(n+3:ℝ) :=
    (eq_div_iff (by positivity : (n+3:ℝ) ≠ 0)).mpr (by linarith)
  have hj : 0 < J n 0 x (last n) := moment_pos n 0 hx _
  refine ⟨x*J n 0 x (last n)*(n+2:ℝ)/(n+3:ℝ),by positivity,?_⟩
  rw [(dW n x (last_pos n) (last_lt n)).deriv,hm,h₁]
  generalize J n 0 x (last n) = u
  have he : 1-last n = (n+1:ℝ)/(n+2:ℝ) := by unfold last; field_simp; ring
  have pe : psi n (last n) = last n := by
    rw [psi,den,he,last]
    field_simp
    ring
  rw [pe,drift,he,last]
  field_simp
  ring

end Mixing.AHT

