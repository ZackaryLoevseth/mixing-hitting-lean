module

public import Mixing.RelabelTimes

@[expose] public section

noncomputable section
open Matrix Finset
namespace Mixing.Bridge

theorem charpoly (C : Chain) : (-C.Q).charpoly = C.B.charpoly := by
  let s := fun x => Real.sqrt (C.pi x)
  let A := diagonal s
  let Y := diagonal (fun x => (s x)⁻¹)
  have pos (x : C.V) : 0 < s x := Real.sqrt_pos.mpr (C.R.pi_pos x)
  have e : C.B = A * (-C.Q * Y) := by
    ext x y
    simp only [A, Y, diagonal_mul, mul_diagonal, show (-C.Q) x y = -C.Q x y from rfl, Chain.B, of_apply]
    change -(C.pi x * C.Q x y) / (s x * s y) = _
    field_simp [(pos x).ne', (pos y).ne']
    rw [show (s x)^2 = C.pi x from Real.sq_sqrt (C.R.pi_pos x).le]
    <;> ring
  have inv : Y*A = 1 := by
    ext x y
    by_cases eq : x = y
    · subst y
      simp [A,Y,(pos x).ne']
    · simp [A,Y,eq]
  rw [e, charpoly_mul_comm A, Matrix.mul_assoc, inv, Matrix.mul_one]

theorem ordered (C : Chain) :
    (-C.Q).charpoly.roots.sort (· ≤ ·) = List.ofFn C.lam := by
  have mon : Monotone C.lam := fun _ _ h => C.B_hermitian.eigenvalues₀_antitone
    (Fin.rev_le_rev.mpr h)
  have r : (-C.Q).charpoly.roots = Multiset.map C.lam Finset.univ.val := by
    rw [charpoly, C.B_hermitian.roots_charpoly_eq_eigenvalues₀]
    change Multiset.map (fun i => C.B_hermitian.eigenvalues₀ i) Finset.univ.val =
      Multiset.map (C.B_hermitian.eigenvalues₀ ∘ Fin.revPerm) Finset.univ.val
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [r]
  simp_rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
  exact mon.sortedLE_ofFn

theorem eigen {n : ℕ} (D : SecondReading.Chain n) (i : ℕ) (hi : i < n) :
    SecondReading.eigenvalue D i = (lift D).lam ⟨i,by rw [size]; exact hi⟩ := by
  change ((-(lift D).Q).charpoly.roots.sort (· ≤ ·)).getD i 0 = _
  rw [ordered, List.getD_eq_getElem _ _ (by simpa [size] using hi), List.getElem_ofFn]
end Mixing.Bridge
