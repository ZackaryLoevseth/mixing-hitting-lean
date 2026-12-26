module

public import Mixing.Median
public import Mixing.RootRegime

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Mixing
variable {ε : ℝ}

def thresholds (ε : ℝ) : Set ℝ := Set.range fun k : ℕ => gamma (k+1) ε / ((k:ℝ)+1)

theorem level_cap (he : 0 < ε) (hu : ε < 1) (k : ℕ) (hk : 1 ≤ k) :
    gamma k ε / (k:ℝ) ≤ 1/ε := by
  have h : 0 < 1/ε := one_div_pos.mpr he
  apply (S_cut k hk he hu h.le).mp
  exact (poisson_upper k hk h).trans_eq (by rw [one_div,one_div,inv_inv])

theorem levels_bounded (he : 0 < ε) (hu : ε < 1) : BddAbove (thresholds ε) := by
  refine ⟨1/ε,?_⟩
  rintro _ ⟨k,rfl⟩
  have q := level_cap he hu (k+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at q
  exact q

theorem universal_lub (he : 0 < ε) (hu : ε < 1) :
    IsLUB (thresholds ε) (universal ε) :=
  isLUB_ciSup (f := fun k : ℕ => gamma (k+1) ε / ((k:ℝ)+1)) (levels_bounded he hu)

theorem scaled_le (he : 0 < ε) (hu : ε < 1) (k : ℕ) (hk : 1 ≤ k) :
    gamma k ε / k ≤ universal ε := by
  cases k with
  | zero => omega
  | succ n =>
    apply (universal_lub he hu).1
    exact ⟨n,by simp⟩

theorem S_upper (he : 0 < ε) (hu : ε < 1) {x : ℝ} (hx : 0 ≤ x)
    (hy : universal ε ≤ x) (k : ℕ) (hk : 1 ≤ k) : S k x ≤ ε :=
  (S_cut k hk he hu hx).mpr ((scaled_le he hu k hk).trans hy)

theorem universal_le (he : 0 < ε) (hu : ε < 1) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ k : ℕ, 1 ≤ k → S k x ≤ ε) : universal ε ≤ x := by
  apply (universal_lub he hu).2
  rintro _ ⟨k,rfl⟩
  simpa using (S_cut (k+1) (by omega) he hu hx).mp (h _ (by omega))

theorem universal_lower (he : 0 < ε) (hu : ε < 1) : 1 ≤ universal ε := by
  let x := universal ε
  have hx : 0 < x := (gamma_scaled 1 le_rfl he hu).1.trans_le (scaled_le he hu 1 le_rfl)
  by_contra! bad
  have h : x < 1 := bad
  have p : x*Real.exp (1-x) < 1 := by
    have e := Real.add_one_lt_exp (sub_ne_zero.mpr h.ne)
    rw [sub_add_cancel] at e
    rw [show 1-x = -(x-1) by ring,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    exact e
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_pos hx (Real.exp_pos (1-x))).le p
  obtain ⟨k,hk,hlt⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (lim.eventually (gt_mem_nhds (sub_pos.mpr hu)))).exists
  have q := poisson_lower k hk hx h
  exact hlt.not_ge ((sub_le_sub_left (S_upper he hu hx.le le_rfl k hk) _).trans q)

theorem half_regime (he : 0 < ε) (hu : ε < 1) (h : 1/2 ≤ ε) : universal ε = 1 :=
  le_antisymm (universal_le he hu zero_le_one fun k hk => (S_median k hk).trans h)
    (universal_lower he hu)

theorem log_regime (he : 0 < ε) (hu : ε < 1) {x : ℝ} (hx : 0 < x)
    (h : Real.exp x = 1+2*x) (hb : ε ≤ Real.exp (-x)) : universal ε = Real.log (1/ε) := by
  let y := Real.log (1/ε)
  have e : Real.exp (-y) = ε := by
    rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 1/ε),one_div,inv_inv]
  have u : x ≤ y := by
    rw [← e, Real.exp_le_exp,neg_le_neg_iff] at hb
    exact hb
  have py := hx.trans_le u
  apply le_antisymm (universal_le he hu py.le (fun k hk => (S_first hx h u k hk).trans_eq e))
  have pu := (show (0:ℝ) ≤ 1 from zero_le_one).trans (universal_lower he hu)
  have b := S_upper he hu pu le_rfl 1 le_rfl
  rw [S_one pu] at b
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (b.trans_eq e.symm))

theorem best_after (he : 0 < ε) (hu : ε < 1) (D : Chain → ℝ → ℝ)
    (hd : ∀ (C : Chain) t, C.d t ≤ D C t) (hs : ∀ (C : Chain) t, D C t ≤ C.sep t) :
    bestAfter D ε (universal ε) := by
  constructor
  · intro C t ht h
    have u := (le_div_iff₀ C.tau_pos).mpr h
    have hn : 2 ≤ C.n := C.size
    let : Nonempty (Fin (C.n-1)) := ⟨⟨0,by omega⟩⟩
    have q := bounds_1_4 C t ht
    refine (hs C t).trans (q.1.trans (q.2.trans ?_))
    exact ciSup_le fun j => S_upper he hu (div_nonneg ht C.tau_pos.le) u (j.val+1) (by omega)
  · intro b hb
    apply (universal_lub he hu).2
    rintro _ ⟨j,rfl⟩
    let k := j+1
    have hk : 1 ≤ k := by omega
    have pg := (gamma_scaled k hk he hu).1
    suffices gamma k ε / k ≤ b by simpa [k] using this
    by_contra! bad
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt bad pg)
    obtain ⟨by',py⟩ := max_lt_iff.mp hy
    have hS : ε < S k y := lt_of_not_ge fun h => hy'.not_ge ((S_cut k hk he hu py.le).mp h)
    obtain ⟨C,_,e⟩ := Ladder.sharp k k hk le_rfl y py ε hS
    exact e.not_ge ((hd C _).trans
      (hb C (y*C.tau) (mul_pos py C.tau_pos).le (mul_le_mul_of_nonneg_right by'.le C.tau_pos.le)))

theorem corollary_1_3 : Corollary_1_3 := by
  refine ⟨root_unique,?_⟩
  intro ε he hu
  have h (C : Chain) (t : ℝ) := (C.d_dbar t).trans (C.dbar_sep t)
  exact ⟨universal_lub he hu,best_after he hu Chain.d (fun _ _ => le_rfl) h,
    best_after he hu Chain.dbar Chain.d_dbar Chain.dbar_sep,
    best_after he hu Chain.sep h (fun _ _ => le_rfl),half_regime he hu,
    fun _ hx heq hle => log_regime he hu hx heq hle⟩
end Mixing

