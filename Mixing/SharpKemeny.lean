module

public import Mixing.LadderLimit

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace Mixing.Ladder
def speeds (k : ℕ) (q : ℝ) (j : ℕ) := if j ≤ k then 1 else 1/q

theorem sum_speeds (k m : ℕ) (h : k ≤ m) (q : ℝ) :
    (∑ l ∈ range m, 1 / speeds k q (l+1)) = (k:ℝ) + ((m-k:ℕ):ℝ) * q := by
  have first : (∑ l ∈ range k, 1 / speeds k q (l+1)) = k := by
    rw [sum_congr rfl (show ∀ l ∈ range k, 1 / speeds k q (l+1) = (1:ℝ) from
      fun l hl => by rw [speeds,ite_eq_left (show l+1 ≤ k from mem_range.mp hl),div_one])]
    simp
  have second : (∑ l ∈ range (m-k), 1 / speeds k q (k+l+1)) = ((m-k:ℕ):ℝ) * q := by
    rw [sum_congr rfl (show ∀ l ∈ range (m-k), 1 / speeds k q (k+l+1) = q from
      fun l _ => by simp [speeds,show ¬ k+l+1 ≤ k by omega])]
    simp [nsmul_eq_mul]
  have e := sum_range_add (fun l => 1 / speeds k q (l+1)) k (m-k)
  rw [Nat.add_sub_of_le h,first,second] at e
  exact e

theorem sharp (k m : ℕ) (hk : 1 ≤ k) (h : k ≤ m) (x : ℝ) (hx : 0 < x)
    (z : ℝ) (hz : z < S k x) :
    ∃ C : Chain, C.n = m+1 ∧ z < C.d (x*C.tau) := by
  let f := fun q : ℝ => tailPart k (x*((k:ℝ)+((m-k:ℕ):ℝ)*q))
  have hc : Continuous f := by unfold f tailPart seriesPart; fun_prop
  have eq : f 0 = S k x := by
    rw [S,sum_tail _ _ (by positivity)]
    simp [f,mul_comm]
  rw [← eq] at hz
  have ev : ∀ᶠ q in 𝓝[>] (0 : ℝ), z < f q :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz)
  obtain ⟨q,he,hq⟩ := (ev.and (show ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q from self_mem_nhdsWithin)).exists
  have hr (l : ℕ) : 0 < speeds k q l := by unfold speeds; split <;> positivity
  let i : State m := ⟨k,by omega⟩
  have step (l : ℕ) (_ : 1 ≤ l) (hl : l ≤ i.val) : speeds k q l = 1 := ite_eq_left hl
  apply witness (speeds k q) (hk.trans h) hr i step x hx z
  rw [sum_speeds k m h]
  exact he

end Mixing.Ladder

namespace Mixing
theorem theorem_1_1 : Theorem_1_1 := by
  refine ⟨bounds_1_4,?_⟩
  intro n hn x hx
  constructor
  · intro C hC
    rw [← hC]
    exact C.all_upper x hx.le
  intro η hη
  let : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i : Fin (n-1) => S (i.val+1) x)
  have h : bestS n x ≤ S (i.val+1) x := ciSup_le hi
  obtain ⟨C,hC,q⟩ := Ladder.sharp (i.val+1) (n-1) (by omega) (by omega) x hx
    (bestS n x - η) ((sub_lt_self _ hη).trans_le h)
  have q' := q.trans_le (C.d_dbar _)
  exact ⟨C,hC.trans (by omega),q,q',q'.trans_le (C.dbar_sep _)⟩
end Mixing

