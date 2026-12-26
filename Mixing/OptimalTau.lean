module

public import Mixing.DistanceDecay
public import Mixing.Levels

@[expose] public section

noncomputable section
open Finset
namespace Mixing

theorem optimal_tau (fam : ℕ → Prop) (D : Chain → ℝ → ℝ)
    (hd : ∀ (C : Chain) t, C.d t ≤ D C t) (hs : ∀ C t, D C t ≤ C.sep t)
    (hc : ∀ C, IsClosed (mixingSet (D C) invE))
    {c : ℝ} (pc : 0 < c)
    (upper : ∀ n, 2 ≤ n → fam n → ∀ k : ℕ, 1 ≤ k → k < n → level k ≤ c)
    (hit : ∃ n, 2 ≤ n ∧ fam n ∧ ∃ k, 1 ≤ k ∧ k < n ∧ level k = c) :
    optimal (fun C => fam C.n) Chain.tau D invE c := by
  have bound (C : Chain) (h : fam C.n) : c*C.tau ∈ mixingSet (D C) invE := by
    refine ⟨(mul_pos pc C.tau_pos).le, (hs C _).trans ((C.all_upper c pc.le).2.2.trans ?_)⟩
    let : Nonempty (Fin (C.n-1)) := ⟨⟨0,by have hn : 2 ≤ C.n := C.size; omega⟩⟩
    refine ciSup_le fun j => ?_
    exact (level_cut _ (by omega) pc.le).mpr (upper C.n C.size h (j.val+1) (by omega) (by omega))
  have min (C : Chain) (h : fam C.n) : IsLeast (mixingSet (D C) invE) (mix (D C) invE) :=
    (hc C).isLeast_csInf ⟨_,bound C h⟩ ⟨0,fun _ hx => hx.1⟩
  refine ⟨min,fun C h => (min C h).2 (bound C h),?_⟩
  intro b hb
  by_contra! bad
  obtain ⟨n,hn,fn,k,hk,kn,eq⟩ := hit
  obtain ⟨y,hy,hyc⟩ := exists_between (max_lt bad pc)
  obtain ⟨hby,py⟩ := max_lt_iff.mp hy
  have hS : invE < S k y := lt_of_not_ge fun le =>
    hyc.not_ge (eq ▸ (level_cut k hk py.le).mp le)
  obtain ⟨C,hn',e⟩ := Ladder.sharp k (n-1) hk (by omega) y py invE hS
  have en : C.n = n := hn'.trans (by omega)
  have fc : fam C.n := en.symm ▸ fn
  have late : mix (D C) invE ≤ y*C.tau :=
    (hb C fc).trans (mul_le_mul_of_nonneg_right hby.le C.tau_pos.le)
  exact e.not_ge ((C.d_anti late).trans ((hd _ _).trans (min C fc).1.2))

theorem optimal_pair (fam : ℕ → Prop) {c : ℝ} (pc : 0 < c)
    (upper : ∀ n, 2 ≤ n → fam n → ∀ k : ℕ, 1 ≤ k → k < n → level k ≤ c)
    (hit : ∃ n, 2 ≤ n ∧ fam n ∧ ∃ k, 1 ≤ k ∧ k < n ∧ level k = c) :
    bothOptimal (fun C => fam C.n) c :=
  ⟨optimal_tau fam Chain.dbar Chain.d_dbar Chain.dbar_sep
    (fun C => C.dbar_closed _) pc upper hit,
   optimal_tau fam Chain.sep (fun C t => (C.d_dbar t).trans (C.dbar_sep t))
    (fun _ _ => le_rfl) (fun C => C.sep_closed _) pc upper hit⟩

end Mixing

