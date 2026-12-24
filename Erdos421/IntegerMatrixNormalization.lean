module

public import Erdos421.IntegerColumnLattice
public import Erdos421.GramMatrixAlgebra


@[expose] public section

/-! An integer normalization A = H C with C admitting an integer right
inverse and |det H| equal to the maximal-minor gcd. The kernel is preserved. -/

namespace Erdos421
noncomputable section
open Matrix Module
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem integer_matrix_mul_left_cancel (H : Matrix ι ι ℤ) (hH : H.det ≠ 0)
    (B C : Matrix ι τ ℤ) (h : H * B = H * C) : B = C := by
  have hinj := Matrix.mulVec_injective_iff.mpr
    (Matrix.linearIndependent_cols_of_det_ne_zero hH)
  ext i j
  have hj : H *ᵥ B.col j = H *ᵥ C.col j := congrArg (fun M => M.col j) h
  exact congr_fun (hinj hj) i

theorem integer_kernel_of_left_factor (H : Matrix ι ι ℤ) (hH : H.det ≠ 0)
    (C : Matrix ι κ ℤ) : LinearMap.ker (H * C).mulVecLin = LinearMap.ker C.mulVecLin := by
  have hinj := Matrix.mulVec_injective_iff.mpr
    (Matrix.linearIndependent_cols_of_det_ne_zero hH)
  ext v
  change (H * C) *ᵥ v = 0 ↔ C *ᵥ v = 0
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply hinj
    simpa only [Matrix.mulVec_zero] using h
  · intro h
    rw [h, Matrix.mulVec_zero]

theorem integer_matrix_normalization (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0) :
    ∃ (H : Matrix ι ι ℤ) (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ),
      A = H * C ∧ H = A * D ∧ C * D = 1 ∧ H.det ≠ 0 ∧
      H.det.natAbs = maximalMinorGcd A := by
  obtain ⟨f, hf⟩ := hA
  let b := integerColumnBasisOfMinor A f hf
  let H := integerColumnBasisMatrix _ b
  have hL : integerColumnLattice H = integerColumnLattice A :=
    integerColumnLattice_basisMatrix _ b
  obtain ⟨C, hC⟩ := integer_matrix_factorization_of_column_lattice_le A H hL.ge
  obtain ⟨D, hD⟩ := integer_matrix_factorization_of_column_lattice_le H A hL.le
  have hdet : H.det.natAbs = maximalMinorGcd A := (maximalMinorGcd_eq_basis_det A b).symm
  have hH : H.det ≠ 0 := by
    intro hzero
    have hpos := (maximalMinorGcd_pos_iff A).mpr ⟨f, hf⟩
    rw [← hdet, hzero, Int.natAbs_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  refine ⟨H, C, D, hC, hD, ?_, hH, hdet⟩
  apply integer_matrix_mul_left_cancel H hH
  calc
    H * (C * D) = (H * C) * D := (Matrix.mul_assoc _ _ _).symm
    _ = A * D := by rw [← hC]
    _ = H := hD.symm
    _ = H * 1 := (Matrix.mul_one H).symm

theorem integer_normalization_gram (A : Matrix ι κ ℤ)
    (H : Matrix ι ι ℤ) (C : Matrix ι κ ℤ) (hA : A = H * C)
    (hdet : H.det.natAbs = maximalMinorGcd A) :
    (A * A.transpose).det = (maximalMinorGcd A : ℤ) ^ 2 * (C * C.transpose).det := by
  have hs : (maximalMinorGcd A : ℤ) ^ 2 = H.det ^ 2 := by
    rw [← hdet, Int.natCast_natAbs, sq_abs]
  rw [hs, hA, matrix_gram_det_mul_left]

theorem exists_primitive_integer_normalization (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0) :
    ∃ (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ), C * D = 1 ∧
      maximalMinorGcd C = 1 ∧ LinearMap.ker A.mulVecLin = LinearMap.ker C.mulVecLin ∧
      (A * A.transpose).det = (maximalMinorGcd A : ℤ) ^ 2 * (C * C.transpose).det := by
  obtain ⟨H, C, D, hAC, _, hCD, hH, hdet⟩ := integer_matrix_normalization A hA
  refine ⟨C, D, hCD, maximalMinorGcd_eq_one_of_right_inverse C D hCD, ?_,
    integer_normalization_gram A H C hAC hdet⟩
  rw [hAC, integer_kernel_of_left_factor H hH]

end
end Erdos421
