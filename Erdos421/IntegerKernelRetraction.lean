module

public import Erdos421.IntegerKernelGram


@[expose] public section

/-! Integral coordinate projections for a kernel basis. The identities
prove that the kernel is a direct summand and remain true after extending
scalars to the reals. -/

namespace Erdos421
noncomputable section
open Matrix Module
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

theorem primitive_integer_kernel_retraction (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) :
    ∃ L : Matrix τ κ ℤ,
      L * (integerKernelBasisMatrix C b).transpose = 1 ∧
      (integerKernelBasisMatrix C b).transpose * L + D * C = 1 := by
  let bFull := integerKernelCompletionBasis C D hCD b
  let U := (Pi.basisFun ℤ κ).toMatrix bFull
  let V := bFull.toMatrix (Pi.basisFun ℤ κ)
  have hVU : V * U = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hUV : U * V = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hright : U.submatrix id Sum.inr = (integerKernelBasisMatrix C b).transpose := by
    ext k t
    simp only [U, Matrix.submatrix_apply, Basis.toMatrix_apply, Pi.basisFun_repr, id_eq,
      integerKernelCompletionBasis_inr, bFull, integerKernelBasisMatrix, Matrix.transpose_apply]
  have hleft : U.submatrix id Sum.inl = D := by
    ext k i
    simp only [U, Matrix.submatrix_apply, Basis.toMatrix_apply, Pi.basisFun_repr, id_eq,
      bFull, integerKernelCompletionBasis_inl, Matrix.col_apply]
  have htop : V.submatrix Sum.inl id = C := by
    ext i k
    simp only [V, Matrix.submatrix_apply, Basis.toMatrix_apply, Pi.basisFun_apply, id_eq,
      bFull, integerKernelCompletionBasis_repr_inl, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.transpose_apply]
  refine ⟨V.submatrix Sum.inr id, ?_, ?_⟩
  · rw [← hright, ← Matrix.submatrix_mul V U Sum.inr id Sum.inr Function.bijective_id,
      hVU]
    ext i j
    simp [Matrix.one_apply]
  · rw [← hright, ← hleft, ← htop]
    have hsplit : U.submatrix id Sum.inr * V.submatrix Sum.inr id +
        U.submatrix id Sum.inl * V.submatrix Sum.inl id = U * V := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.submatrix_apply, id_eq]
      exact add_comm _ _
    rw [hsplit, hUV]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem integer_kernel_basis_annihilated (A : Matrix ι κ ℤ)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    A * (integerKernelBasisMatrix A b).transpose = 0 := by
  ext i t
  exact congr_fun (b t).property i

theorem integer_kernel_basis_right_inverse (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    ∃ L : Matrix τ κ ℤ, integerKernelBasisMatrix A b * L.transpose = 1 := by
  obtain ⟨C, D, hCD, _, hker, _⟩ := exists_primitive_integer_normalization A hA
  let bC := b.map (LinearEquiv.ofEq _ _ hker)
  obtain ⟨L, hL, _⟩ := primitive_integer_kernel_retraction C D hCD bC
  refine ⟨L, ?_⟩
  have h := congrArg Matrix.transpose hL
  have hB : integerKernelBasisMatrix C bC = integerKernelBasisMatrix A b := by ext t k; rfl
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one, hB] using h

theorem integer_kernel_basis_maximalMinorGcd (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    maximalMinorGcd (integerKernelBasisMatrix A b) = 1 := by
  obtain ⟨L, hL⟩ := integer_kernel_basis_right_inverse A hA b
  exact maximalMinorGcd_eq_one_of_right_inverse _ _ hL

end
end Erdos421
