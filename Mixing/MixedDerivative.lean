module

public import Mixing.MixedFormula

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Mixing.AHT

def rateB (n : ℕ) (a : ℝ) := (n+1:ℝ)/(1-a)
def gapB (n : ℕ) (a : ℝ) := 1/a-rateB n a
def drift (n : ℕ) (a : ℝ) := 1/a^2+(n+1:ℝ)/(1-a)^2
def J (n j : ℕ) (x a : ℝ) := moment n j x (gapB n a)
def W (n : ℕ) (x a : ℝ) := J n 1 x a - a*x*J n 0 x a
def amplitude (n : ℕ) (x a : ℝ) := pref n (rateB n a) x / (a^2*(1-a))

variable (n : ℕ) {a x : ℝ}

theorem rateB_pos (hu : a < 1) : 0 < rateB n a :=
  div_pos (by positivity) (sub_pos.mpr hu)

theorem amplitude_pos (ha : 0 < a) (hu : a < 1) (x : ℝ) : 0 < amplitude n x a := by
  have hq := rateB_pos n hu
  have h := sub_pos.mpr hu
  unfold amplitude pref
  positivity

theorem dq (hu : a < 1) : HasDerivAt (rateB n) ((n+1:ℝ)/(1-a)^2) a := by
  convert ((hasDerivAt_const a (n+1:ℝ)).div ((hasDerivAt_id' a).const_sub 1)
    (sub_pos.mpr hu).ne') using 1 <;> first | rfl | ring

theorem dc (ha : 0 < a) (hu : a < 1) : HasDerivAt (gapB n) (-drift n a) a := by
  convert (((hasDerivAt_const a (1:ℝ)).div (hasDerivAt_id' a) ha.ne').sub (dq n hu)) using 1
    <;> first | rfl | (unfold drift; ring)

theorem dJ (j : ℕ) (x : ℝ) (ha : 0 < a) (hu : a < 1) :
    HasDerivAt (J n j x) (drift n a * J n (j+1) x a) a := by
  convert (dmoment n j x (gapB n a)).comp a (dc n ha hu) using 1
    <;> first | rfl | (unfold J; ring)

theorem dW (x : ℝ) (ha : 0 < a) (hu : a < 1) :
    HasDerivAt (W n x) (drift n a * (J n 2 x a - a*x*J n 1 x a) - x*J n 0 x a) a := by
  convert (dJ n 1 x ha hu).sub (((hasDerivAt_id' a).mul_const x).mul
    (dJ n 0 x ha hu)) using 1 <;> first | rfl | (simp only [Nat.zero_add]; ring)

theorem dpref (x : ℝ) (hu : a < 1) :
    HasDerivAt (fun z => pref n (rateB n z) x)
      (pref n (rateB n a) x * (rateB n a-x*((n+1:ℝ)/(1-a)^2))) a := by
  have h := dq n hu
  convert ((((h.neg.mul_const x).exp).mul (h.pow (n+1))).div_const
    (n.factorial : ℝ)) using 1 <;> try rfl
  simp only [pref,Pi.neg_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  generalize Real.exp _ = u
  have hs := sub_pos.mpr hu
  unfold rateB
  field_simp
  ring

theorem dtail_rate (x : ℝ) (hu : a < 1) :
    HasDerivAt (fun z => tailPart (n+1) (rateB n z*x))
      (-pref n (rateB n a) x * (x^(n+1)/(1-a))) a := by
  convert (dtail n (rateB n a*x)).comp a ((dq n hu).mul_const x) using 1 <;> try rfl
  simp only [pref,mul_pow,pow_succ,neg_mul]
  generalize Real.exp _ = u
  have hs := sub_pos.mpr hu
  unfold rateB
  field_simp

theorem arithmetic {k a x p u v : ℝ} (ha : 0 < a) (hu : a < 1) :
    -p * (((k+(1/a-k/(1-a))*x)*u - (1/a-k/(1-a))*v)/(1-a)) +
      (p*(k/(1-a)-x*(k/(1-a)^2))*u+p*((1/a^2+k/(1-a)^2)*v)) =
    p/(a^2*(1-a)) * (v-a*x*u) := by
  have h := sub_pos.mpr hu
  field_simp
  ring

theorem dmixed (hx : 0 ≤ x) (ha : 0 < a) (hu : a < 1) :
    HasDerivAt (fun z => mixed (n+1) z x) (amplitude n x a * W n x a) a := by
  have h := (dtail_rate n x hu).add ((dpref n x hu).mul (dJ n 0 x ha hu))
  have q : (fun z => mixed (n+1) z x) =ᶠ[𝓝 a] (fun z =>
      tailPart (n+1) (rateB n z*x) + pref n (rateB n z) x * J n 0 x z) := by
    filter_upwards [Ioo_mem_nhds ha hu] with z hz
    exact mixed_formula n hz.1 (rateB_pos n hz.2) hx rfl
  apply HasDerivAt.congr_of_eventuallyEq _ q
  convert h using 1
  rw [← moment_base n x (gapB n a)]
  unfold W amplitude drift J gapB rateB
  exact (arithmetic ha hu).symm

end Mixing.AHT

