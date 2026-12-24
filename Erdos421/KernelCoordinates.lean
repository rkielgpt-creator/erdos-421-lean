module

public import Erdos421.IntegerKernelRetraction
public import Mathlib.Data.Real.Basic


@[expose] public section

/-! Kernel coordinates from split matrix identities, over an arbitrary
commutative ring. These identities can be transported from integers to
reals without a denominator-clearing assumption. -/

namespace Erdos421
noncomputable section
open Matrix Module

variable {R ι κ τ : Type*} [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

def matrixKernelCoordinates (C : Matrix ι κ R) (D : Matrix κ ι R)
    (K : Matrix κ τ R) (L : Matrix τ κ R)
    (hCK : C * K = 0) (hLK : L * K = 1) (hproj : K * L + D * C = 1) :
    (τ → R) ≃ₗ[R] (LinearMap.ker C.mulVecLin) where
  toFun x := ⟨K *ᵥ x, by
    change C *ᵥ (K *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hCK, Matrix.zero_mulVec]⟩
  invFun x := L *ᵥ (x : κ → R)
  left_inv x := by
    change L *ᵥ (K *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hLK, Matrix.one_mulVec]
  right_inv x := by
    apply Subtype.ext
    have hx : C *ᵥ (x : κ → R) = 0 := x.property
    have h := congrArg (fun M => M *ᵥ (x : κ → R)) hproj
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      add_zero, Matrix.one_mulVec] using h
  map_add' x y := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' c x := Subtype.ext (Matrix.mulVec_smul _ _ _)

omit [DecidableEq ι] in
theorem matrixKernelCoordinates_apply (C : Matrix ι κ R) (D : Matrix κ ι R)
    (K : Matrix κ τ R) (L : Matrix τ κ R)
    (hCK : C * K = 0) (hLK : L * K = 1) (hproj : K * L + D * C = 1) (x : τ → R) :
    (matrixKernelCoordinates C D K L hCK hLK hproj x : κ → R) = K *ᵥ x := rfl

def realMatrix (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (Int.castRingHom ℝ)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem realMatrix_mul (A : Matrix ι κ ℤ) (B : Matrix κ τ ℤ) :
    realMatrix (A * B) = realMatrix A * realMatrix B := Matrix.map_mul

omit [Fintype ι] in
theorem realMatrix_one : realMatrix (1 : Matrix ι ι ℤ) = 1 := by
  simp [realMatrix]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem realMatrix_zero : realMatrix (0 : Matrix ι κ ℤ) = 0 := by
  simp [realMatrix]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem realMatrix_add (A B : Matrix ι κ ℤ) : realMatrix (A + B) = realMatrix A + realMatrix B := by
  ext i j
  exact Int.cast_add _ _

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem realMatrix_transpose (A : Matrix ι κ ℤ) : realMatrix A.transpose = (realMatrix A).transpose := rfl

def primitiveRealKernelBasis (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) :
    Basis τ ℝ (LinearMap.ker (realMatrix C).mulVecLin) := by
  let L := Classical.choose (primitive_integer_kernel_retraction C D hCD b)
  have hLK := (Classical.choose_spec (primitive_integer_kernel_retraction C D hCD b)).1
  have hproj := (Classical.choose_spec (primitive_integer_kernel_retraction C D hCD b)).2
  have hCK' := congrArg realMatrix (integer_kernel_basis_annihilated C b)
  have hLK' := congrArg realMatrix hLK
  have hproj' := congrArg realMatrix hproj
  rw [realMatrix_mul, realMatrix_zero] at hCK'
  rw [realMatrix_mul, realMatrix_one] at hLK'
  rw [realMatrix_add, realMatrix_mul, realMatrix_mul, realMatrix_one] at hproj'
  exact (Pi.basisFun ℝ τ).map
    (matrixKernelCoordinates (realMatrix C) (realMatrix D)
      (realMatrix (integerKernelBasisMatrix C b).transpose) (realMatrix L) hCK' hLK' hproj')

theorem primitiveRealKernelBasis_apply (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) (t : τ) (k : κ) :
    (primitiveRealKernelBasis C D hCD b t : κ → ℝ) k = ((b t : κ → ℤ) k : ℝ) := by
  simp only [primitiveRealKernelBasis, Basis.map_apply, Pi.basisFun_apply,
    matrixKernelCoordinates_apply, Matrix.mulVec_single_one]
  rfl

end
end Erdos421
