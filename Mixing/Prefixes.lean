module

public import Mixing.Quantile
public import Mixing.MicchelliWilloughby

@[expose] public section

noncomputable section
open Matrix Finset Polynomial
namespace Mixing.Chain
variable (C : Chain)

def rate (i : ℕ) : ℝ := if h : i < C.n then C.B_hermitian.eigenvalues₀ ⟨i,h⟩ else 0
def scaleProd (k : ℕ) := ∏ i ∈ range k, C.rate i
def weightProd (k : ℕ) (j : C.V) := ∏ i ∈ range k, (C.rate i - C.l j)
def rowPoly (k : ℕ) (x y : C.V) (t : ℝ) :=
  ∑ j, C.weightProd k j * Real.exp (-C.l j*t) * C.U x j * C.U y j

theorem rate_idx (i : Fin C.n) : C.rate i.val = C.l (C.idx i) := by
  rw [rate, dite_eq_left i.isLt]
  change _ = C.B_hermitian.eigenvalues₀ (C.idx.symm (C.idx i))
  rw [Equiv.symm_apply_apply]

theorem rate_pos (i : ℕ) (hi : i < C.n-1) : 0 < C.rate i := by
  let j : Fin C.n := ⟨i,by omega⟩
  change 0 < C.rate j.val
  rw [rate_idx]
  apply C.modeFacts.pos
  apply mem_erase.mpr
  refine ⟨?_, mem_univ _⟩
  intro e
  have he : j = C.zeroIdx.rev := C.idx.injective e
  have eq := congrArg Fin.val he
  simp [j,zeroIdx,Fin.val_rev] at eq
  omega

theorem charpoly_rates : (-C.B).charpoly =
    ∏ i ∈ range C.n, (X - Polynomial.C (-C.rate i)) := by
  have h : -C.B = C.U * diagonal (fun i => -C.l i) * star C.U := by
    have e : C.B = C.U * diagonal C.l * star C.U := C.B_hermitian.spectral_theorem
    rw [e, ← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]
  rw [h, charpoly_mul_comm, ← Matrix.mul_assoc,
    show star C.U * C.U = 1 from Unitary.coe_star_mul_self C.B_hermitian.eigenvectorUnitary,
    one_mul, charpoly_diagonal, Finset.prod_range]
  rw [← C.idx.prod_comp]
  simp_rw [rate_idx]

theorem prefix_mw (k : ℕ) (hk : k ≤ C.n) (x y : C.V) :
    0 ≤ aeval (-C.B) (∏ i ∈ range k, (X - Polynomial.C (-C.rate i))) x y := by
  apply MicchelliWilloughby.nonneg C.B_hermitian.neg _ _ C.charpoly_rates hk
  · intro a b ne
    have pa : 0 < C.pi a := C.R.pi_pos _
    have pb : 0 < C.pi b := C.R.pi_pos _
    change 0 ≤ -(C.B a b)
    simp only [B,Q,of_apply,ite_eq_right ne,sub_zero,neg_div,neg_neg]
    exact div_nonneg (mul_nonneg pa.le (C.R.q_nonneg _ _)) (by positivity)
  · intro i j hij hj
    simp only [rate, dite_eq_left hj, dite_eq_left (lt_of_le_of_lt hij hj), neg_le_neg_iff]
    exact C.B_hermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

theorem poly_action (k : ℕ) (x j : C.V) :
    (aeval (-C.B) (∏ i ∈ range k, (X - Polynomial.C (-C.rate i))) * C.U) x j =
      C.weightProd k j * C.U x j := by
  induction k generalizing x with
  | zero => simp [weightProd]
  | succ k ih =>
    have ev : ∑ y, C.B x y * C.U y j = C.l j * C.U x j :=
      congrFun (C.B_hermitian.mulVec_eigenvectorBasis j) x
    rw [prod_range_succ, mul_comm _ (X - _), map_mul, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_assoc, Matrix.sub_mul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [show ∀ A : Matrix C.V C.V ℝ, (-A) x j = -A x j from fun _ => rfl,
      ih]
    rw [Matrix.mul_apply]
    simp_rw [ih, mul_left_comm (C.B x _) (C.weightProd k j), ← mul_sum, ev]
    unfold weightProd
    rw [prod_range_succ]
    ring

theorem rowPoly_nonneg (k : ℕ) (hk : k ≤ C.n) (x y : C.V) : 0 ≤ C.rowPoly k x y 0 := by
  let A := aeval (-C.B) (∏ i ∈ range k, (X - Polynomial.C (-C.rate i)))
  have eq : (A*C.U*star C.U) x y = C.rowPoly k x y 0 := by
    rw [Matrix.mul_apply]
    unfold A rowPoly
    simp only [poly_action, star_eq_conjTranspose, conjTranspose_apply, star_trivial,
      mul_zero, Real.exp_zero, mul_one]
  rw [Matrix.mul_assoc, show C.U * star C.U = 1 from
    Unitary.coe_mul_star_self C.B_hermitian.eigenvectorUnitary, Matrix.mul_one] at eq
  exact (C.prefix_mw k hk x y).trans_eq eq
end Mixing.Chain
