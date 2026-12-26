module

public import Mixing.BridgeHit

@[expose] public section

noncomputable section
namespace Mixing.Bridge

theorem equality (h : EqualityTwo) : SecondReading.Equality_two_states := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a t ha ht
    obtain ⟨C,p,r,H,_,hs,hd⟩ := h.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, L.M.trans hs, ?_⟩
    rw [L.uniform, um]
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,_,hs,hd⟩ := h.2.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, L.h.trans hs, ?_⟩
    rw [L.uniform, uh']
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,_,hs,hd⟩ := h.2.2.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, L.T.trans hs, ?_⟩
    rw [L.uniform, ut]
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,hb,hs,hd⟩ := h.2.2.2.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, balanced L H (hb trivial), L.T.trans hs, ?_⟩
    rw [L.sep, ← neg_div, ← neg_mul]
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,hb,hs,hd⟩ := h.2.2.2.2.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, balanced L H (hb trivial), L.T.trans hs, ?_⟩
    rw [L.dbar, ← neg_div, ← neg_mul]
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,hb,hs,hd⟩ := h.2.2.2.2.2.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, balanced L H (hb trivial), L.M.trans hs, ?_⟩
    rw [L.d, ← neg_div]
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,_,hs,hd⟩ := h.2.2.2.2.2.2.1 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, L.h.trans hs, ?_⟩
    rw [L.d, dh']
    exact hd
  · intro a t ha ht
    obtain ⟨C,p,r,H,_,hs,hd⟩ := h.2.2.2.2.2.2.2 a ha t ht
    obtain ⟨D,⟨L⟩⟩ := rename C H.2.2.1
    refine ⟨D, L.T.trans hs, ?_⟩
    rw [L.d, dt]
    exact hd

theorem three (h : Theorem_1_7) : SecondReading.Theorem_1_7 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx hcut
    obtain ⟨C,hc,hd⟩ := h.1 x hx hcut
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    refine ⟨D, ?_⟩
    rw [L.sep, L.T, ← neg_mul]
    exact hd
  · intro x hx hcut
    obtain ⟨C,hc,hd⟩ := h.2.1 x hx hcut
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    refine ⟨D, ?_⟩
    rw [L.dbar, L.T, ← neg_mul]
    exact hd
  · intro x hx hcut
    obtain ⟨C,hc,hd⟩ := h.2.2.1 x hx hcut
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    refine ⟨D, ?_⟩
    rw [L.d, L.M, dm]
    exact hd
  · intro x hx hcut
    obtain ⟨C,hc,hd⟩ := h.2.2.2.1 x hx hcut
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    refine ⟨D, ?_⟩
    rw [L.d, L.h, dh']
    exact hd
  · intro x hx hcut
    obtain ⟨C,hc,hd⟩ := h.2.2.2.2 x hx hcut
    obtain ⟨D,⟨L⟩⟩ := rename C hc
    refine ⟨D, ?_⟩
    rw [L.d, L.T, dt]
    exact hd

theorem approx_sup {ι : Type} (f : ι → ℝ) (u v : ℝ) (bd : ∀ i, f i ≤ v)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ i, u-ε < f i) :
    u ≤ SecondReading.maxRange f ∧ SecondReading.maxRange f ≤ v := by
  obtain ⟨i,_⟩ := approx 1 one_pos
  have b : BddAbove (Set.range f) := ⟨v,by rintro _ ⟨j,rfl⟩; exact bd j⟩
  refine ⟨?_, csSup_le ⟨_,i,rfl⟩ (by rintro _ ⟨j,rfl⟩; exact bd j)⟩
  by_contra! lt
  obtain ⟨j,hj⟩ := approx _ (sub_pos.mpr lt)
  have le : f j ≤ SecondReading.maxRange f := le_csSup b ⟨j,rfl⟩
  linarith

theorem proposition (h : Proposition_7_1) : SecondReading.Proposition_7_1 := by
  intro x hx hq
  obtain ⟨bd,approx⟩ := h x hx hq
  unfold SecondReading.allChainSepAtCommute
  apply approx_sup
  · rintro ⟨n,D⟩
    dsimp only
    rw [(identity D).sep, (identity D).T]
    exact bd _
  · intro ε he
    obtain ⟨C,lt⟩ := approx ε he
    obtain ⟨D,⟨L⟩⟩ := rename C (n := C.n) rfl
    refine ⟨⟨C.n,D⟩,?_⟩
    dsimp only
    rw [L.sep, L.T, ← neg_div, ← neg_mul]
    exact lt
end Mixing.Bridge

