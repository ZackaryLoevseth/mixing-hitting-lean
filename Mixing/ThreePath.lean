module

public import Mixing.Universal
public import Mixing.BestTime

@[expose] public section

noncomputable section
open Finset
namespace Mixing

structure PathData (C : Chain) (i j k : C.V) (a b c r s : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hr : 0 < r
  hs : 0 < s
  mass : a+b+c = 1
  length : r+s = 1
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  all : (univ : Finset C.V) = {i,j,k}
  pa : C.pi i = a
  pb : C.pi j = b
  pc : C.pi k = c
  left : ∀ f, C.R.L f i = (f i - f j)/(a*r)
  right : ∀ f, C.R.L f k = (f k - f j)/(c*s)
  mid : ∀ f, C.R.L f j = (f j - f i)/(b*r) + (f j - f k)/(b*s)

theorem path_exists {a b c r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hs : 0 < s) (mass : a+b+c = 1) (len : r+s = 1) :
    ∃ C : Chain, C.n = 3 ∧ ∃ i j k, PathData C i j k a b c r s := by
  let π : Fin 3 → ℝ := ![a,b,c]
  let w : Matrix (Fin 3) (Fin 3) ℝ := !![0,1/r,0; 1/r,0,1/s; 0,1/s,0]
  have pos (x : Fin 3) : 0 < π x := by fin_cases x <;> simp [π,ha,hb,hc]
  let R : Coal.Rev (Fin 3) := {
    pi := π
    q := fun x y => w x y / π x
    pi_pos := pos
    pi_sum := by simp [π,Fin.sum_univ_succ]; linarith
    q_nonneg := fun x y => div_nonneg (by fin_cases x <;> fin_cases y <;> simp [w] <;> positivity) (pos x).le
    rev := fun x y => by
      rw [mul_div_cancel₀ _ (pos x).ne',mul_div_cancel₀ _ (pos y).ne']
      fin_cases x <;> fin_cases y <;> simp [w]
  }
  have irr : R.Irreducible := by
    intro x y
    apply Relation.ReflTransGen.trans (b := (1 : Fin 3))
    · fin_cases x
      · exact .single (show 0 < 1/r/a by positivity)
      · exact .refl
      · exact .single (show 0 < 1/s/c by positivity)
    · fin_cases y
      · exact .single (show 0 < 1/r/b by positivity)
      · exact .refl
      · exact .single (show 0 < 1/s/b by positivity)
  let C : Chain := { V := Fin 3, size := by simp, R := R, irr := irr }
  refine ⟨C, by change Fintype.card (Fin 3) = 3; simp, 0, 1, 2,
    ha,hb,hc,hr,hs,mass,len,by exact (by decide : (0:Fin 3) ≠ 1),by exact (by decide : (0:Fin 3) ≠ 2),by exact (by decide : (1:Fin 3) ≠ 2),?_,rfl,rfl,rfl,?_,?_,?_⟩
  · change (univ : Finset (Fin 3)) = {0,1,2}
    decide
  all_goals
    intro f
    simp [C,Coal.Rev.L,R,π,w,Fin.sum_univ_succ]
    <;> field_simp <;> ring

namespace PathData
variable {C : Chain} {i j k : C.V} {a b c r s : ℝ} (D : PathData C i j k a b c r s)
include D

theorem mean (f : C.V → ℝ) : C.R.E f = a*f i+b*f j+c*f k := by
  simp [Coal.Rev.E,D.all,D.ij,D.jk,D.ik,show C.R.pi i = a from D.pa,show C.R.pi j = b from D.pb,show C.R.pi k = c from D.pc,add_assoc]

theorem cases (x : C.V) : x = i ∨ x = j ∨ x = k := by
  have u := mem_univ x
  rw [D.all] at u
  simpa using u

end PathData
end Mixing
