module

public import Erdos421.KernelCoordinates


@[expose] public section

/-! Every integer basis of the kernel of a full-row-rank integer matrix
extends to a real basis of the real kernel, with the same coordinates. -/

namespace Erdos421
noncomputable section
open Matrix Module
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

omit [DecidableEq κ] in
theorem real_kernel_of_left_factor (H : Matrix ι ι ℝ) (hH : H.det ≠ 0)
    (C : Matrix ι κ ℝ) : LinearMap.ker (H * C).mulVecLin = LinearMap.ker C.mulVecLin := by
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

theorem exists_real_kernel_basis (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    ∃ bR : Basis τ ℝ (LinearMap.ker (realMatrix A).mulVecLin),
      ∀ t k, (bR t : κ → ℝ) k = ((b t : κ → ℤ) k : ℝ) := by
  obtain ⟨H, C, D, hAC, _, hCD, hH, _⟩ := integer_matrix_normalization A hA
  have hkerZ : LinearMap.ker A.mulVecLin = LinearMap.ker C.mulVecLin := by
    rw [hAC, integer_kernel_of_left_factor H hH]
  let bC := b.map (LinearEquiv.ofEq _ _ hkerZ)
  have hHR : (realMatrix H).det ≠ 0 := by
    have he : (realMatrix H).det = (H.det : ℝ) := ((Int.castRingHom ℝ).map_det H).symm
    rw [he]
    exact_mod_cast hH
  have hkerR : LinearMap.ker (realMatrix A).mulVecLin =
      LinearMap.ker (realMatrix C).mulVecLin := by
    rw [hAC, realMatrix_mul, real_kernel_of_left_factor (realMatrix H) hHR]
  refine ⟨(primitiveRealKernelBasis C D hCD bC).map (LinearEquiv.ofEq _ _ hkerR.symm), ?_⟩
  intro t k
  exact primitiveRealKernelBasis_apply C D hCD bC t k

def realKernelBasis (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    Basis τ ℝ (LinearMap.ker (realMatrix A).mulVecLin) :=
  Classical.choose (exists_real_kernel_basis A hA b)

theorem realKernelBasis_apply (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) (t : τ) (k : κ) :
    (realKernelBasis A hA b t : κ → ℝ) k = ((b t : κ → ℤ) k : ℝ) :=
  Classical.choose_spec (exists_real_kernel_basis A hA b) t k

end
end Erdos421
