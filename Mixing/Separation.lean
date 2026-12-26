module

public import Mixing.Decay

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem separation : SeparationBound := by
  intro C t ht
  refine ciSup_le fun x => ciSup_le fun y => ?_
  rw [C.kernel]
  have e : -4 * C.synth (fun j => C.q t j * C.f j x) y ≤
      ∑ j ∈ C.modes, C.q t j * (C.f j x - C.f j y)^2 := by
    unfold Chain.synth
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hq : 0 ≤ C.q t j := (Real.exp_pos _).le
    linarith [mul_nonneg hq (sq_nonneg (C.f j x + C.f j y))]
  linarith [C.decay t ht x y]
end Mixing
