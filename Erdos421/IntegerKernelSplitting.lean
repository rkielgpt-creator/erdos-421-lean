module

public import Erdos421.IntegerMatrixNormalization
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Tactic.Abel


@[expose] public section

/-! An explicit splitting of an integer matrix with an integer right
inverse, and completion of a kernel basis to a basis of the ambient
integer module. No choice of a rational complement is assumed. -/

namespace Erdos421
noncomputable section
open Matrix Module

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def integerKernelSplit (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ) (hCD : C * D = 1) :
    ((ι → ℤ) × LinearMap.ker C.mulVecLin) ≃ₗ[ℤ] (κ → ℤ) where
  toFun y := D *ᵥ y.1 + y.2
  invFun x := (C *ᵥ x, ⟨x - D *ᵥ (C *ᵥ x), by
    change C *ᵥ (x - D *ᵥ (C *ᵥ x)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec, sub_self]⟩)
  left_inv y := by
    rcases y with ⟨a, b⟩
    have hb : C *ᵥ (b : κ → ℤ) = 0 := b.property
    apply Prod.ext
    · change C *ᵥ (D *ᵥ a + (b : κ → ℤ)) = a
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec, hb, add_zero]
    · apply Subtype.ext
      change D *ᵥ a + (b : κ → ℤ) - D *ᵥ (C *ᵥ (D *ᵥ a + (b : κ → ℤ))) = b
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec, hb, add_zero]
      abel
  right_inv x := by
    change D *ᵥ (C *ᵥ x) + (x - D *ᵥ (C *ᵥ x)) = x
    abel
  map_add' x y := by
    change D *ᵥ (x.1 + y.1) + ((x.2 : κ → ℤ) + (y.2 : κ → ℤ)) =
      (D *ᵥ x.1 + (x.2 : κ → ℤ)) + (D *ᵥ y.1 + (y.2 : κ → ℤ))
    rw [Matrix.mulVec_add]
    abel
  map_smul' r x := by
    change D *ᵥ (r • x.1) + r • (x.2 : κ → ℤ) = r • (D *ᵥ x.1 + (x.2 : κ → ℤ))
    rw [Matrix.mulVec_smul, smul_add]

theorem integerKernelSplit_apply (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ) (hCD : C * D = 1)
    (y : (ι → ℤ) × LinearMap.ker C.mulVecLin) :
    integerKernelSplit C D hCD y = D *ᵥ y.1 + y.2 := rfl

theorem integerKernelSplit_symm_fst (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ) (hCD : C * D = 1)
    (x : κ → ℤ) : ((integerKernelSplit C D hCD).symm x).1 = C *ᵥ x := rfl

def integerKernelCompletionBasis (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ) (hCD : C * D = 1)
    (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) : Basis (ι ⊕ τ) ℤ (κ → ℤ) :=
  ((Pi.basisFun ℤ ι).prod b).map (integerKernelSplit C D hCD)

theorem integerKernelCompletionBasis_inr (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) (t : τ) :
    integerKernelCompletionBasis C D hCD b (Sum.inr t) = (b t : κ → ℤ) := by
  simp only [integerKernelCompletionBasis, Basis.map_apply, integerKernelSplit_apply,
    Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Matrix.mulVec_zero, zero_add]

theorem integerKernelCompletionBasis_inl (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) (i : ι) :
    integerKernelCompletionBasis C D hCD b (Sum.inl i) = D.col i := by
  simp only [integerKernelCompletionBasis, Basis.map_apply, integerKernelSplit_apply,
    Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Pi.basisFun_apply,
    Submodule.coe_zero, add_zero, Matrix.mulVec_single_one]

theorem integerKernelCompletionBasis_repr_inl (C : Matrix ι κ ℤ) (D : Matrix κ ι ℤ)
    (hCD : C * D = 1) (b : Basis τ ℤ (LinearMap.ker C.mulVecLin)) (x : κ → ℤ) (i : ι) :
    (integerKernelCompletionBasis C D hCD b).repr x (Sum.inl i) = (C *ᵥ x) i := by
  simp only [integerKernelCompletionBasis, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl,
    Pi.basisFun_repr, integerKernelSplit_symm_fst]

end
end Erdos421
