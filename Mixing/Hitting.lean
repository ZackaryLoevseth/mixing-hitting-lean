module

public import Mixing.Statements

@[expose] public section

noncomputable section
open Finset
namespace Mixing.Chain
variable (C : Chain)

/-- Mean hitting times from the path integral satisfy the first-step system. -/
theorem hit_system : C.R.IsHit C.H := by
  obtain ⟨m, hm⟩ := Coal.exists_isHit C.irr
  have eq : C.H = m := by
    funext x y
    unfold H Coal.hitTime
    rw [Coal.meanHit_walk C.irr hm, ENNReal.toReal_ofReal (hm.nonneg C.irr x y)]
  rw [eq]
  exact hm

end Mixing.Chain
