module

public import Mixing.PathDerivative

@[expose] public section

noncomputable section
open Filter Finset
open scoped Topology
namespace Mixing.PathData

def pertTime (X Y Z r δ : ℝ) := X + Y*r*δ + Z*r*δ^2

theorem perturb {p X Y Z ρ : ℝ} (hp : p ∈ probs) (hx : 0 < X) (hρ : 0 ≤ ρ)
    (h : 0 < 1-ρ*p-Y-2*X/p) :
    ∃ (C : Chain) (r δ : ℝ), C.n = 3 ∧ C.T = 1 ∧ C.h = 1-p+δ*r ∧
    C.M = (1-p)^2+2*(1-p)*δ*r+δ^2*r ∧
    (ρ = 0 → decayAt X (p*(1-p)) < C.sep (pertTime X Y Z r δ) ∧
      (1-p)*decayAt X (p*(1-p)) < C.d (pertTime X Y Z r δ)) ∧
    (ρ = 1 → decayAt X (p*(1-p)) < C.dbar (pertTime X Y Z r δ)) := by
  have ap := hp.1
  have cp : 0 < 1-p := by linarith [hp.2]
  let w := p*(1-p)
  have wp : 0 < w := mul_pos ap cp
  let g := fun r : ℝ => 1-r-ρ*p-Y+X*(r-2*(1-p))/w
  have g0 : 0 < g 0 := by
    rw [show g 0 = 1-ρ*p-Y-2*X/p by unfold g w; field_simp; ring]
    exact h
  have gt : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < g r :=
    (show ContinuousAt g 0 by unfold g; fun_prop).eventually (lt_mem_nhds g0)
  obtain ⟨r,hr,gr,hr1⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((gt.and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds)).exists
  have hs := sub_pos.mpr hr1
  let T := fun δ => (p-δ)*(δ+(1-p))*r+p*(1-p)*(1-r)
  let P := fun δ => (p-δ)*δ*(1-p)*r*(1-r)
  let u := r*(r-2*(1-p))
  let v := r*(1-r)
  have vp : 0 < v := mul_pos hr hs
  have idd := hasDerivAt_id' (0:ℝ)
  have dT : HasDerivAt T (u+v) 0 := by
    convert! (((idd.const_sub p).fun_mul (idd.add_const (1-p))).mul_const r).add_const
      (p*(1-p)*(1-r)) using 1
    unfold u v; ring
  have dP : HasDerivAt P (w*v) 0 := by
    convert! ((((idd.const_sub p).fun_mul idd).mul_const (1-p)).mul_const r).mul_const (1-r) using 1
    unfold w v; ring
  obtain ⟨L,F,l,f,dl,df,roots⟩ := split_roots wp (by unfold T w; ring) (by simp [P]) dT dP
  let t := pertTime X Y Z r
  let z := fun δ => ρ*(p-δ)*δ*r
  have dt : HasDerivAt t (Y*r) 0 := by
    convert! ((idd.const_mul (Y*r)).const_add X).fun_add ((idd.pow 2).const_mul (Z*r)) using 1
    norm_num
  have dz : HasDerivAt z (ρ*p*r) 0 := by
    convert! (((idd.const_sub p).const_mul ρ).fun_mul idd).mul_const r using 1
    ring
  have t0 : t 0 = X := by simp [t,pertTime]
  have tp : 0 < t 0 := t0.symm ▸ hx
  have better := gain wp tp l f (by simp [z]) dl df dt dz (by
    rw [t0]; unfold v u; unfold g at gr
    exact (mul_pos hr gr).trans_eq (by ring))
  have timepos : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < t δ := dt.continuousAt.eventually (lt_mem_nhds tp)
  obtain ⟨δ,hδ,hpδ,ht,hf,⟨diff,sum,prod⟩,gain'⟩ :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      (((gt_mem_nhds ap).filter_mono nhdsWithin_le_nhds).and
      ((timepos.filter_mono nhdsWithin_le_nhds).and
      ((positive_right df vp).and (roots.and better))))).exists
  rw [f] at hf
  rw [t0] at gain'
  obtain ⟨C,n,i,j,k,D⟩ := path_exists (sub_pos.mpr hpδ) hδ cp hr hs (by ring) (by ring)
  have maxs := D.maxima (by linarith [hp.2])
  have ends := D.endpoints (hf.trans diff) hf diff (by rw [sum]; unfold T; ring) prod (t δ)
  have small := gain'.trans_le (lowBound ht hf diff
    (show 0 ≤ z δ by unfold z; have := sub_pos.mpr hpδ; positivity))
  refine ⟨C,r,δ,n,D.commute,by rw [maxs.1]; ring,by rw [maxs.2]; ring,?_,?_⟩
  · intro eq
    rw [show z δ = 0 by simp [z,eq],zero_mul,zero_div,sub_zero,← ends.1] at small
    constructor
    · rw [← D.pc] at small
      exact small.trans_le ((Chain.at_sup (fun y => 1-C.P (t δ) i y/C.pi y) k).trans
        (Chain.at_sup (fun x => ⨆ y, 1-C.P (t δ) x y/C.pi y) i))
    · refine lt_of_lt_of_le ?_ (C.d_point (t δ) i k)
      rw [D.pc]
      have pr := mul_lt_mul_of_pos_left small cp
      rwa [mul_sub,mul_one,mul_div_cancel₀ _ cp.ne'] at pr
  · intro eq
    rw [show z δ = (p-δ)*δ*r by simp [z,eq],← ends.2] at small
    have point := C.tv_event (C.P (t δ) k) (C.P (t δ) i) {k}
    simp only [sum_singleton] at point
    exact small.trans_le ((le_abs_self _).trans (point.trans
      ((Chain.at_sup (fun y => C.tv (C.P (t δ) k) (C.P (t δ) y)) i).trans
        (Chain.at_sup (fun x => ⨆ y, C.tv (C.P (t δ) x) (C.P (t δ) y)) k))))

end Mixing.PathData
