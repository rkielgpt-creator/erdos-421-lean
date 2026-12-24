module

public import Erdos421.BivariateDegreeBounds
public import Mathlib.RingTheory.Norm.Basic


@[expose] public section

/-! A sharp degree bound for the norm of a polynomial on a monic plane curve.
The determinant uses row/column degree offsets; these cancel for every
permutation, giving the product of the two total-degree bounds. -/

namespace Erdos421
noncomputable section
open Polynomial Finset Matrix

variable {K : Type*} [Field K]

theorem polynomial_determinant_degree_offsets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial K)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, A i j ≠ 0 → (A i j).natDegree + w i ≤ e + w j) :
    A.det.natDegree ≤ Fintype.card ι * e := by
  classical
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_mul_le (p := (Equiv.Perm.sign σ : Polynomial K))).trans
  by_cases hz : (∏ i, A (σ i) i) = 0
  · simp [hz]
  have hne (i : ι) : A (σ i) i ≠ 0 := by
    intro hi
    exact hz (prod_eq_zero (mem_univ i) hi)
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hA (σ i) i (hne i))
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ w] at hsum
  simp only [sum_const, card_univ, smul_eq_mul] at hsum
  have hdeg : (∏ i, A (σ i) i).natDegree ≤ ∑ i, (A (σ i) i).natDegree :=
    natDegree_prod_le _ _
  have hsign : (Equiv.Perm.sign σ : Polynomial K).natDegree = 0 := by
    exact natDegree_eq_zero_of_isUnit ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _))
  rw [hsign, zero_add]
  omega

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem adjoinRoot_leftMulMatrix_entry (F : Polynomial (Polynomial K)) (hF : F.Monic)
    (G : Polynomial (Polynomial K)) (i j : Fin (AdjoinRoot.powerBasis' hF).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hF).basis (AdjoinRoot.mk F G) i j =
      ((G * X ^ j.val) %ₘ F).coeff i.val := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, (AdjoinRoot.powerBasis' hF).basis_eq_pow]
  change (AdjoinRoot.powerBasisAux' hF).repr
    (AdjoinRoot.mk F G * (AdjoinRoot.root F) ^ j.val) i = _
  rw [AdjoinRoot.root, ← map_pow, ← map_mul, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]

theorem bivariate_intersection_norm_degree_le (F : Polynomial (Polynomial K))
    (hF : F.Monic) (hdegree : BivariateDegreeLE F F.natDegree)
    (G : Polynomial (Polynomial K)) (e : ℕ) (hG : BivariateDegreeLE G e) :
    (Algebra.norm (Polynomial K) (AdjoinRoot.mk F G)).natDegree ≤ F.natDegree * e := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hF).basis]
  have h := polynomial_determinant_degree_offsets
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hF).basis (AdjoinRoot.mk F G))
    Fin.val e (fun i j hij => ?_)
  · simpa only [Fintype.card_fin, AdjoinRoot.powerBasis'_dim] using h
  · rw [adjoinRoot_leftMulMatrix_entry] at hij ⊢
    have hshift : BivariateDegreeLE (G * X ^ j.val) (e + j.val) := by
      simpa using bivariateDegreeLE_mul_C_X_pow hG 1 j.val
    exact bivariateDegreeLE_modByMonic F hF hdegree _ _ hshift i.val hij

end
end Erdos421
