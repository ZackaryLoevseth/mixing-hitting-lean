module

public import Mixing.ExcludeTriple

@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Mixing.AHT
variable {a : ℕ → ℝ} {s : Finset ℕ} {b x : ℝ}

def block (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k+1 => sm b (block b k)

theorem block_F (hb : 0 < b) (he : ∀ j ∈ s, a j = b) (t : ℝ) (ht : 0 ≤ t) :
    F s a t = block b s.card t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    let : IsProbabilityMeasure exponentials := exp_prob
    simp [F,total,block,ht]
  | @insert i s hi ih =>
    have et (j) (hj : j ∈ s) := he j (mem_insert_of_mem hj)
    have h (j) (hj : j ∈ s) : 0 ≤ a j := hb.le.trans_eq (et j hj).symm
    have ei := he i (mem_insert_self i s)
    rw [extend hi h (hb.trans_eq ei.symm) (ih et) t ht,card_insert_of_notMem hi,block,ei]

theorem block_formula (hb : 0 < b) (k : ℕ) (hx : 0 ≤ x) :
    block b k x = 1-tailPart k (x/b) := by
  have e := block_F (s := range k) (a := fun _ => b) hb (fun _ _ => rfl) x hx
  rw [card_range] at e
  rw [← e,← sumCDF_formula k _ (div_nonneg hx hb.le)]
  have eq : {ω | total (range k) (fun _ => b) ω ≤ x} =
      {ω | GammaSum k ω ≤ x/b} := by
    ext ω
    simp only [Set.mem_ofPred,total,GammaSum,← mul_sum,le_div_iff₀' hb]
  rw [F,eq,sumCDF]

theorem flat (hp : 0 < s.card) (he : ∀ i ∈ s, a i = b) (hs : ∑ i ∈ s, a i = 1)
    (hx : 0 ≤ x) : F s a x = 1 - S s.card x := by
  have e : (s.card : ℝ) * b = 1 := by
    simpa [nsmul_eq_mul] using (show (∑ _ ∈ s, b) = 1 from (sum_congr rfl he).symm.trans hs)
  have pk : 0 < (s.card : ℝ) := by exact_mod_cast hp
  have hb : b = 1/s.card := (eq_div_iff pk.ne').mpr ((mul_comm _ _).trans e)
  rw [block_F (one_div_pos.mpr pk) (fun i hi => (he i hi).trans hb) x hx,
    block_formula (one_div_pos.mpr pk) _ hx,S,sum_tail _ _ (by positivity),one_div,div_inv_eq_mul,mul_comm x]

theorem support (ha : a ∈ simplex s) :
    ∃ u : Finset ℕ, u ⊆ s ∧ (∀ i ∈ u, 0 < a i) ∧ ∑ i ∈ u, a i = 1 ∧ F s a = F u a := by
  let u := s.filter (fun i => 0 < a i)
  have sub : u ⊆ s := filter_subset _ _
  have z (i) (hi : i ∈ s) (hn : i ∉ u) : a i = 0 :=
    le_antisymm (le_of_not_gt fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)) (ha.1 i).1
  refine ⟨u,sub,fun _ h => (mem_filter.mp h).2,(sum_subset sub z).trans ha.2,?_⟩
  have eq : total s a = total u a := by
    funext ω
    exact (sum_subset sub (fun i hi hn => by rw [z i hi hn,zero_mul])).symm
  funext t
  rw [F,F,eq]

def mixed (k : ℕ) (a x : ℝ) := 1 - sm a (block ((1-a)/k) k) x

theorem alternatives {s : Finset ℕ} {a : ℕ → ℝ} {x : ℝ} (ha : a ∈ simplex s) (hx : 0 < x)
    (h : ∀ b ∈ simplex s, F s a x ≤ F s b x) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ s.card ∧ 1 - F s a x = S k x) ∨
    ∃ k : ℕ, 1 ≤ k ∧ k+1 ≤ s.card ∧ ∃ p : ℝ, 0 < p ∧ p < 1/(k+1:ℝ) ∧
      1 - F s a x = mixed k p x := by
  obtain ⟨u,sub,pos,tot,eq⟩ := support ha
  have hn : u.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at tot
    exact zero_ne_one tot
  obtain ⟨i,hi,hmin⟩ := exists_min_image u a hn
  have pi := pos i hi
  rw [eq]
  by_cases hf : ∀ j ∈ u, a j = a i
  · left
    exact ⟨u.card,card_pos.mpr hn,card_le_card sub,by rw [flat (card_pos.mpr hn) hf tot hx.le,
      sub_sub_cancel]⟩
  right
  push Not at hf
  obtain ⟨j,hj,ne⟩ := hf
  have ij := (hmin j hj).lt_of_ne (Ne.symm ne)
  let r := u.erase i
  have jr : j ∈ r := mem_erase.mpr ⟨ne_of_apply_ne a ne,hj⟩
  have pk : 0 < r.card := card_pos.mpr ⟨j,jr⟩
  have pkr : 0 < (r.card : ℝ) := by exact_mod_cast pk
  have he : ∀ l ∈ r, a l = a j := by
    intro l hl
    obtain ⟨ln,lu⟩ := mem_erase.mp hl
    apply le_antisymm
    · by_contra! gt
      exact no_triple ha hx h (sub hi) (sub hj) (sub lu) (ne_of_apply_ne a ij.ne) pi ij.le gt
    · by_contra! lt
      exact no_triple ha hx h (sub hi) (sub lu) (sub hj) (Ne.symm ln) pi (hmin l lu) lt
  have mass : a i + (r.card : ℝ) * a j = 1 := by
    have q : ∑ l ∈ r, a l = (r.card : ℝ)*a j :=
      (sum_congr rfl he).trans (by simp [nsmul_eq_mul])
    rw [← q,add_sum_erase _ _ hi,tot]
  have lt : a i < 1/(r.card+1:ℝ) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left ij pkr]
  have eb : (1-a i)/r.card = a j := (div_eq_iff pkr.ne').mpr (by linarith)
  refine ⟨r.card,pk,?_,a i,pi,lt,?_⟩
  · rw [show r.card+1 = u.card from card_erase_add_one hi]
    exact card_le_card sub
  · have e := extend (show i ∉ r from notMem_erase _ _)
      (fun l _ => (ha.1 l).1) pi (block_F (pos j hj) he) x hx.le
    rw [show insert i r = u from insert_erase hi] at e
    rw [e,mixed,eb]

/-- The only remaining analytic case for a positive threshold is one smaller weight. -/
theorem spectral_alternatives (C : Chain) (t : ℝ) (ht : 0 < t) :
    spectralTail C t ≤ bestS C.n (t/C.tau) ∨
    ∃ k : ℕ, 1 ≤ k ∧ k+1 ≤ C.n-1 ∧ ∃ p : ℝ, 0 < p ∧ p < 1/(k+1:ℝ) ∧
      spectralTail C t ≤ mixed k p (t/C.tau) := by
  obtain ⟨a,ha,h⟩ := attains (t/C.tau) ⟨C.alpha,C.alpha_ok⟩
  have le : spectralTail C t ≤ 1 - F (range (C.n-1)) a (t/C.tau) := by
    rw [C.normalized_tail]
    exact sub_le_sub_left (h _ C.alpha_ok) _
  have q := alternatives ha (div_pos ht C.tau_pos) h
  rw [card_range] at q
  rcases q with ⟨k,hk,hm,e⟩|⟨k,hk,hm,p,hp,hu,e⟩
  · left
    let j : Fin (C.n-1) := ⟨k-1,by omega⟩
    have g := le_ciSup (f := fun i : Fin (C.n-1) => S (i.val+1) (t/C.tau))
      (Set.finite_range _).bddAbove j
    rw [show j.val+1 = k from Nat.sub_add_cancel hk] at g
    exact (le.trans_eq e).trans g
  · exact Or.inr ⟨k,hk,hm,p,hp,hu,le.trans_eq e⟩

end Mixing.AHT


