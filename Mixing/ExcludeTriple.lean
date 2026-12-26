module

public import Mixing.ModeShift

@[expose] public section

noncomputable section
open Finset
namespace Mixing.AHT

variable {s : Finset ℕ} {a : ℕ → ℝ} {i j k : ℕ} {x : ℝ}

theorem sm_congr {f g : ℝ → ℝ} (h : ∀ t, 0 ≤ t → f t = g t) (b x : ℝ) (hx : 0 ≤ x) :
    sm b f x = sm b g x := by
  unfold sm
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le hx] at hz
  dsimp only
  rw [h _ hz.1]

theorem slope_congr {f g : ℝ → ℝ} (h : ∀ t, 0 ≤ t → f t = g t) (b c x : ℝ) (hx : 0 ≤ x) :
    slope b c f x = slope b c g x := by
  unfold slope flux
  rw [h _ hx,sm_congr h c x hx,sm_congr (sm_congr h c) b x hx]

theorem pair_opt (ha : a ∈ simplex s) (hx : 0 < x)
    (h : ∀ b ∈ simplex s, F s a x ≤ F s b x)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hp : 0 < a i) (hl : a i ≤ a j) :
    0 ≤ slope (a i) (a j) (F s a) x ∧
      (a i < a j → slope (a i) (a j) (F s a) x = 0) := by
  let r := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hne,hj⟩
  have ri : i ∉ insert j r := by simp [r,hne]
  have rj : j ∉ r := notMem_erase _ _
  have e : insert i (insert j r) = s := by
    unfold r
    rw [insert_erase hj',insert_erase hi]
  have hr : ∀ k ∈ r, 0 ≤ a k := fun k _ => (ha.1 k).1
  obtain ⟨f,hf,he⟩ := represents hr
  have form {b : ℕ → ℝ} (hb : ∀ k ∈ r, b k = a k) (bi : 0 < b i) (bj : 0 < b j)
      (t : ℝ) (ht : 0 ≤ t) :
      F s b t = sm (b i) (sm (b j) f) t := by
    have hbr : ∀ k ∈ r, 0 ≤ b k := fun k hk => (hb k hk).symm ▸ hr k hk
    have hm : ∀ k ∈ insert j r, 0 ≤ b k := by
      intro k hk
      rcases mem_insert.mp hk with rfl|hh
      · exact bj.le
      · exact hbr _ hh
    rw [← e]
    exact extend ri hm bi (extend rj hbr bj (by rw [same b hb]; exact he)) t ht
  have org := form (b := a) (fun _ _ => rfl) hp (hp.trans_le hl)
  rw [slope_congr org _ _ _ hx.le]
  apply optimum hp (hp.trans_le hl) hf x hl
  intro c d pc pd eq
  let b := fun k => if k = i then c else if k = j then d else a k
  have bi : b i = c := by simp [b]
  have bj : b j = d := by simp [b,Ne.symm hne]
  have br : ∀ k ∈ r, b k = a k := by
    intro k hk
    simp [b,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  have bound : a i + a j ≤ 1 := by
    have q := ha.2
    rw [← e,sum_insert ri,sum_insert rj,← add_assoc] at q
    linarith [sum_nonneg hr]
  have valid : b ∈ simplex s := by
    constructor
    · intro k
      unfold b
      split
      · exact ⟨pc.le,by linarith⟩
      split
      · exact ⟨pd.le,by linarith⟩
      · exact ha.1 k
    · have q := ha.2
      rw [← e,sum_insert ri,sum_insert rj,← add_assoc] at q ⊢
      rw [bi,bj,← eq,show ∑ k ∈ r, b k = ∑ k ∈ r, a k from sum_congr rfl br,q]
  have pr := h b valid
  rw [org x hx.le,form br (bi.symm ▸ pc) (bj.symm ▸ pd) x hx.le,bi,bj] at pr
  exact pr

theorem no_triple (ha : a ∈ simplex s) (hx : 0 < x)
    (h : ∀ b ∈ simplex s, F s a x ≤ F s b x)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hne : i ≠ j)
    (hp : 0 < a i) (hl : a i ≤ a j) (hlt : a j < a k) : False := by
  have pb := hp.trans_le hl
  have pc := pb.trans hlt
  obtain ⟨f,hf,e⟩ := good_rep (s := s) (a := a) (fun j _ => (ha.1 j).1)
  have u := (pair_opt ha hx h hi hj hne hp hl).1
  have v := (pair_opt ha hx h hi hk (ne_of_apply_ne a (hl.trans_lt hlt).ne) hp
    (hl.trans hlt.le)).2 (hl.trans_lt hlt)
  rw [slope_congr e _ _ _ hx.le,slope_density hp pb hf] at u
  rw [slope_congr e _ _ _ hx.le,slope_density hp pc hf] at v
  exact impossible pb pc hlt hx (hf.density hp) u v

end Mixing.AHT

