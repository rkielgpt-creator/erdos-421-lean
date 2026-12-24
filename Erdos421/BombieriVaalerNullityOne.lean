module

public import Erdos421.IntegerKernelDeterminant


@[expose] public section

/-! The sharp Bombieri–Vaaler bound when the kernel has rank one.
The vector is a generator of the actual integer kernel. Its Euclidean
length is the normalized determinant, so each coordinate has the required
bound. No geometry-of-numbers hypothesis is used in this special case. -/

namespace Erdos421
noncomputable section
open Matrix Finset Module
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem integer_kernel_rank_one (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (hcard : Fintype.card κ = Fintype.card ι + 1) :
    Module.finrank ℤ (LinearMap.ker A.mulVecLin) = 1 := by
  have h := integer_kernel_finrank A hA
  omega

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem integer_kernel_rank_one_gram (A : Matrix ι κ ℤ)
    (b : Basis (Fin 1) ℤ (LinearMap.ker A.mulVecLin)) :
    (integerKernelBasisMatrix A b * (integerKernelBasisMatrix A b).transpose).det =
      ∑ k, ((b 0 : κ → ℤ) k) ^ 2 := by
  rw [Matrix.det_fin_one]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, integerKernelBasisMatrix, pow_two]

omit [DecidableEq κ] in
theorem coordinate_abs_le_sqrt_sum_sq (v : κ → ℝ) (i : κ) :
    |v i| ≤ Real.sqrt (∑ k, v k ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (v k))
    (Finset.mem_univ i))

theorem bombieri_vaaler_nullity_one (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (hcard : Fintype.card κ = Fintype.card ι + 1) :
    ∃ v : κ → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 ∧
      ∀ i, |(v i : ℝ)| ≤ Real.sqrt ((A * A.transpose).det : ℝ) /
        (maximalMinorGcd A : ℝ) := by
  let b := Module.finBasisOfFinrankEq ℤ (LinearMap.ker A.mulVecLin)
    (integer_kernel_rank_one A hA hcard)
  let v : κ → ℤ := b 0
  have hv : v ≠ 0 := by
    intro h
    exact b.ne_zero 0 (Subtype.ext h)
  refine ⟨v, hv, (b 0).property, ?_⟩
  intro i
  rw [← integer_kernel_determinant_formula A hA b, integerKernelDeterminant,
    integer_kernel_rank_one_gram]
  simpa only [Int.cast_sum, Int.cast_pow] using
    coordinate_abs_le_sqrt_sum_sq (fun k => (v k : ℝ)) i

end
end Erdos421
