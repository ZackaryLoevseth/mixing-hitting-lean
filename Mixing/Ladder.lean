module

public import Mixing.Anchor

@[expose] public section

noncomputable section
open Finset Matrix
namespace Mixing.Ladder

variable {m : ℕ}
abbrev State (m : ℕ) := Fin (m+1)
def weight (m : ℕ) (p : ℝ) (i : State m) := p^i.val
def norm (m : ℕ) (p : ℝ) := ∑ i, weight m p i
def law (m : ℕ) (p : ℝ) (i : State m) := weight m p i / norm m p

def down (r : ℕ → ℝ) (i j : State m) : ℝ :=
  if i.val = j.val+1 then r i.val else 0

def jump (r : ℕ → ℝ) (p : ℝ) (i j : State m) : ℝ :=
  down r i j + p * down r j i + p * weight m p j

def generator (m : ℕ) (r : ℕ → ℝ) (p : ℝ) : Matrix (State m) (State m) ℝ :=
  Matrix.of fun i j => jump r p i j - if i = j then ∑ k, jump r p i k else 0

theorem norm_zero (m : ℕ) : norm m 0 = 1 := by
  unfold norm
  rw [sum_eq_single (0 : State m)]
  · simp [weight]
  · intro i _ hi
    exact zero_pow (show i.val ≠ 0 from fun e => hi (Fin.ext e))
  · simp

theorem norm_pos (m : ℕ) {p : ℝ} (hp : 0 < p) : 0 < norm m p :=
  sum_pos (fun i _ => pow_pos hp _) univ_nonempty

theorem cont_law (m : ℕ) : ContinuousAt (fun p => law m p 0) 0 := by
  have f : Continuous (fun p => weight m p 0) := by unfold weight; fun_prop
  have g : Continuous (norm m) := by unfold norm weight; fun_prop
  exact f.continuousAt.div g.continuousAt (by rw [norm_zero]; norm_num)

theorem cont_gen (m : ℕ) (r : ℕ → ℝ) : Continuous (generator m r) := by
  apply continuous_matrix
  intro i j
  simp only [generator,of_apply,jump,weight]
  split <;> fun_prop

theorem detailed (r : ℕ → ℝ) (p : ℝ) (i j : State m) :
    law m p i * jump r p i j = law m p j * jump r p j i := by
  have bal (i j : State m) :
      weight m p i * down r i j = p * weight m p j * down r i j := by
    unfold down weight
    split
    · rename_i h
      rw [h,pow_succ]; ring
    · ring
  unfold law jump
  linear_combination (norm m p)⁻¹ * bal i j - (norm m p)⁻¹ * bal j i

theorem jump_pos {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {p : ℝ} (hp : 0 < p) (i j : State m) :
    0 < jump r p i j := by
  have h (x y : State m) : 0 ≤ down r x y := by
    unfold down
    split
    · exact (hr _).le
    · exact le_rfl
  exact add_pos_of_nonneg_of_pos (add_nonneg (h i j) (mul_nonneg hp.le (h j i)))
    (mul_pos hp (pow_pos hp _))

def chain (hm : 1 ≤ m) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {p : ℝ} (hp : 0 < p) : Chain where
  V := State m
  size := by simp [State]; omega
  R := {
    pi := law m p
    q := jump r p
    pi_pos := fun i => div_pos (pow_pos hp _) (norm_pos m hp)
    pi_sum := by unfold law; rw [← sum_div]; exact div_self (norm_pos m hp).ne'
    q_nonneg := fun i j => (jump_pos hr hp i j).le
    rev := detailed r p
  }
  irr := fun i j => Relation.ReflTransGen.single (jump_pos hr hp i j)

end Mixing.Ladder

