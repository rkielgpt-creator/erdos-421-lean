module

public import Erdos421.IntegerKernelGram
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity


@[expose] public section

/-! The Gram definition of kernel-lattice determinant and its normalized
maximal-minor formula. This is an arithmetic determinant identity; no
geometric small-vector assertion is assumed. -/

namespace Erdos421
noncomputable section
open Matrix Module
open scoped Classical

variable {ι κ τ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]

def integerKernelDeterminant (A : Matrix ι κ ℤ)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) : ℝ :=
  Real.sqrt ((integerKernelBasisMatrix A b *
    (integerKernelBasisMatrix A b).transpose).det : ℝ)

theorem integer_kernel_determinant_formula (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    integerKernelDeterminant A b =
      Real.sqrt ((A * A.transpose).det : ℝ) / (maximalMinorGcd A : ℝ) := by
  have hpos : (0 : ℝ) < maximalMinorGcd A := by
    exact_mod_cast (maximalMinorGcd_pos_iff A).mpr hA
  have hgram : ((A * A.transpose).det : ℝ) = (maximalMinorGcd A : ℝ) ^ 2 *
      ((integerKernelBasisMatrix A b * (integerKernelBasisMatrix A b).transpose).det : ℝ) := by
    exact_mod_cast integer_kernel_gram_determinant A hA b
  rw [hgram, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  simp only [integerKernelDeterminant, mul_div_cancel_left₀ _ (ne_of_gt hpos)]

theorem integer_kernel_determinant_basis_independent (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin))
    (c : Basis σ ℤ (LinearMap.ker A.mulVecLin)) :
    integerKernelDeterminant A b = integerKernelDeterminant A c := by
  rw [integer_kernel_determinant_formula A hA b,
    integer_kernel_determinant_formula A hA c]

omit [DecidableEq κ] in
theorem integer_kernel_finrank (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0) :
    Fintype.card ι + Module.finrank ℤ (LinearMap.ker A.mulVecLin) = Fintype.card κ := by
  obtain ⟨C, D, hCD, _, hker, _⟩ := exists_primitive_integer_normalization A hA
  rw [hker]
  have h := (integerKernelSplit C D hCD).finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using h

end
end Erdos421
