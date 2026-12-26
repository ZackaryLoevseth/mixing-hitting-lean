module

public import Mixing.BridgeOptimal

@[expose] public section

noncomputable section
open Finset MeasureTheory ProbabilityTheory
namespace Mixing.Bridge

theorem marginal {k : ℕ} (g : Fin k → ℕ) (hg : Function.Injective g) :
    Measure.map (fun ω : ℕ → ℝ => fun i => ω (g i)) exponentials =
      SecondReading.independentExponentials k := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := fun _ : ℕ => expMeasure 1
  have ind : iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have eq := (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun i => fun ω : ℕ → ℝ => ω (g i)) (μ := Measure.infinitePi μ)
    (fun i => (measurable_pi_apply (g i)).aemeasurable)).mp (ind.precomp hg)
  simp_rw [Measure.infinitePi_map_eval] at eq
  exact eq

theorem gammaTail (k : ℕ) (y : ℝ) :
    SecondReading.gammaTail k y = exponentials.real {ω | y < GammaSum k ω} := by
  unfold SecondReading.gammaTail SecondReading.gammaSum Measure.real
  rw [← marginal (fun i : Fin k => i.val) Fin.val_injective, Measure.map_apply
      (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  simp only [Set.preimage_ofPred_eq, GammaSum, ← Fin.sum_univ_eq_sum_range]

theorem gammaQ (k : ℕ) (ε : ℝ) : SecondReading.gammaQuantile k ε = gamma k ε := by
  simp only [SecondReading.gammaQuantile, gammaTail, gamma]

theorem inv : Real.exp (-1) = invE := by rw [Real.exp_neg, invE, one_div]

theorem tG (k : ℕ) : SecondReading.tGamma k = tk k := by
  rw [SecondReading.tGamma, gammaQ, inv, tk]

theorem fixedG (n : ℕ) : SecondReading.optimalFixedConstant n = fixedN n := by
  simp only [SecondReading.optimalFixedConstant, fixedN, tG]

theorem tail (k : ℕ) (x : ℝ) : SecondReading.S k x = S k x := gammaTail k _

theorem best (n : ℕ) (x : ℝ) : SecondReading.maxS n x = bestS n x := by
  unfold SecondReading.maxS bestS iSup
  apply congrArg sSup
  ext z
  simp only [Set.mem_image, Set.mem_ofPred, Set.mem_range, tail]
  constructor
  · rintro ⟨k,⟨h₁,h₂⟩,rfl⟩
    exact ⟨⟨k-1,by omega⟩,by simp [Nat.sub_add_cancel h₁]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k.val+1,⟨by omega,by omega⟩,rfl⟩

theorem factor (ε : ℝ) : SecondReading.Cepsilon ε = universal ε := by
  unfold SecondReading.Cepsilon universal iSup
  apply congrArg sSup
  ext z
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_range, gammaQ]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k-1,by rw [Nat.sub_add_cancel hk, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Nat.sub_add_cancel hk]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k+1,by omega,by simp⟩

theorem skip_zero (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∑ i : Fin m, if i.val = 0 then 0 else f i.val) =
      ∑ j : Fin (m-1), f (j.val+1) := by
  cases m with
  | zero => omega
  | succ m => simp [Fin.sum_univ_succ]

theorem spectral {n : ℕ} (D : SecondReading.Chain n) (t : ℝ) :
    SecondReading.spectralTail D t = spectralTail (lift D) t := by
  let g := fun i : Fin (n-1) => i.val+1
  have inj : Function.Injective g := fun a b h => Fin.ext (Nat.add_right_cancel h)
  unfold SecondReading.spectralTail spectralTail Measure.real
  rw [← marginal g inj, Measure.map_apply (by fun_prop)
    (measurableSet_lt measurable_const (by fun_prop))]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred]
  let f := fun j : ℕ => ω j / SecondReading.eigenvalue D j
  have sz := size D
  have nn := D.card_ge_two
  have e : (∑ i : Fin (lift D).n, if i.val = 0 then (0:ℝ) else ω i.val / (lift D).lam i) =
      ∑ j : Fin (n-1), f (j.val+1) := by
    refine Eq.trans ?_ (skip_zero (lift D).n (by omega) f |>.trans (by rw [sz]))
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [eigen D i.val (by omega)]
  rw [e]
end Mixing.Bridge
