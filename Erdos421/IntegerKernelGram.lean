module

public import Erdos421.IntegerKernelSplitting
public import Erdos421.ComplementaryGramDeterminants


@[expose] public section

/-! The determinant of the Gram matrix of an actual integer kernel
basis. Normalization and a completed integer basis give the exact gcd
factor appearing in the Bombieri–Vaaler determinant formula. -/

namespace Erdos421
noncomputable section
open Matrix Module
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

def integerKernelBasisMatrix (A : Matrix ι κ ℤ)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) : Matrix τ κ ℤ :=
  fun t k => (b t : κ → ℤ) k

theorem primitive_integer_kernel_gram (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) :
    (C * C.transpose).det =
      (integerKernelBasisMatrix C b * (integerKernelBasisMatrix C b).transpose).det := by
  let bFull := integerKernelCompletionBasis C D hCD b
  have hcard : Fintype.card (ι ⊕ τ) = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis bFull, Module.finrank_fintype_fun_eq_card]
  let e : (ι ⊕ τ) ≃ κ := Fintype.equivOfCardEq hcard
  let b₀ : Basis (ι ⊕ τ) ℤ (κ → ℤ) := (Pi.basisFun ℤ κ).reindex e.symm
  let U := b₀.toMatrix bFull
  let V := bFull.toMatrix b₀
  have hVU : V * U = 1 := Basis.toMatrix_mul_toMatrix_flip bFull b₀
  have hbottom : inverseBottomColumns U = (integerKernelBasisMatrix C b).submatrix id e := by
    ext t j
    change (b₀.repr (bFull (Sum.inr t))) j = (b t : κ → ℤ) (e j)
    rw [integerKernelCompletionBasis_inr]
    simp only [b₀, Basis.repr_reindex_apply, Equiv.symm_symm, Pi.basisFun_repr]
  have htop : inverseTopRows V = C.submatrix id e := by
    ext i j
    change (bFull.repr (b₀ j)) (Sum.inl i) = C i (e j)
    rw [integerKernelCompletionBasis_repr_inl]
    simp only [b₀, Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]
  have h := integer_complementary_gram_identity U V hVU
  rw [hbottom, htop, matrix_gram_column_reindex, matrix_gram_column_reindex] at h
  exact h.symm

theorem integer_kernel_gram_determinant (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    (A * A.transpose).det = (maximalMinorGcd A : ℤ) ^ 2 *
      (integerKernelBasisMatrix A b * (integerKernelBasisMatrix A b).transpose).det := by
  obtain ⟨C, D, hCD, _, hker, hgram⟩ := exists_primitive_integer_normalization A hA
  let bC := b.map (LinearEquiv.ofEq _ _ hker)
  have hB : integerKernelBasisMatrix C bC = integerKernelBasisMatrix A b := by
    ext t k
    rfl
  rw [hgram, primitive_integer_kernel_gram C D hCD bC, hB]

end
end Erdos421
