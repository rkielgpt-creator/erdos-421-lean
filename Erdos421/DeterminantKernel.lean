module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.DotProduct


@[expose] public section

/-! A rectangular integer matrix whose maximal minors vanish has a nonzero
integer kernel vector. The proof expands a Gram determinant and uses positivity
of a sum of integer squares, so no denominator-clearing assumption is needed. -/

namespace Erdos421
noncomputable section
open Matrix Finset Equiv

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem determinant_rectangular_product {R : Type*} [CommRing R]
    (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ f : ι → κ, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  calc
    (A * B).det = ∑ f : ι → κ, ∑ σ : Perm ι,
        (↑(Perm.sign σ) : R) * ∏ i, A (σ i) (f i) * B (f i) i := by
      simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
      rw [sum_comm]
    _ = ∑ f : ι → κ, (A.submatrix id f).det * ∏ i, B (f i) i := by
      simp only [det_apply', submatrix_apply, id_eq, sum_mul, prod_mul_distrib, mul_assoc]

theorem gram_determinant_zero_of_minors (A : Matrix κ ι ℤ)
    (hminor : ∀ f : ι → κ, (A.submatrix f id).det = 0) :
    (A.transpose * A).det = 0 := by
  rw [determinant_rectangular_product]
  apply sum_eq_zero
  intro f _
  have hf : (A.transpose.submatrix id f).det = 0 := by
    rw [← transpose_submatrix, det_transpose]
    exact hminor f
  rw [hf, zero_mul]

theorem integer_kernel_of_vanishing_minors (A : Matrix κ ι ℤ)
    (hminor : ∀ f : ι → κ, (A.submatrix f id).det = 0) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 := by
  obtain ⟨c, hc, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (gram_determinant_zero_of_minors A hminor)
  refine ⟨c, hc, dotProduct_self_eq_zero.mp ?_⟩
  have hdot := congrArg (fun v => c ⬝ᵥ v) hz
  simpa only [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_zero]
    using hdot

end
end Erdos421
