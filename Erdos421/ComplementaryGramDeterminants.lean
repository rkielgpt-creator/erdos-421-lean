module

public import Erdos421.GramMatrixAlgebra
public import Mathlib.Algebra.Group.Int.Units


@[expose] public section

/-! Complementary blocks of inverse integer matrices have equal Gram
determinants. Two block-triangular determinant calculations prove the
identity without assuming a lattice-duality or covolume formula. -/

namespace Erdos421
noncomputable section
open Matrix

variable {R ι κ : Type*} [CommRing R]

def inverseTopRows (V : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix ι (ι ⊕ κ) R :=
  V.submatrix Sum.inl id

def inverseBottomColumns (U : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix κ (ι ⊕ κ) R :=
  (U.submatrix id Sum.inr).transpose

def mixedInverseRows (U V : Matrix (ι ⊕ κ) (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Sum.elim (inverseTopRows V) (inverseBottomColumns U)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mixedInverseRows_mul (U V : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hVU : V * U = 1) :
    mixedInverseRows U V * U = Matrix.fromBlocks 1 0
      ((inverseBottomColumns U * U).submatrix id Sum.inl)
      (inverseBottomColumns U * (inverseBottomColumns U).transpose) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · change (V * U) (Sum.inl i) (Sum.inl j) = (1 : Matrix ι ι R) i j
    rw [hVU]
    simp only [Matrix.one_apply, Sum.inl.injEq]
  · change (V * U) (Sum.inl i) (Sum.inr j) = 0
    rw [hVU]
    simp only [Matrix.one_apply, Sum.inl_ne_inr, ↓reduceIte]
  · rfl
  · rfl

theorem mixedInverseRows_mul_transpose (U V : Matrix (ι ⊕ κ) (ι ⊕ κ) R)
    (hVU : V * U = 1) :
    mixedInverseRows U V * V.transpose = Matrix.fromBlocks
      (inverseTopRows V * (inverseTopRows V).transpose)
      ((inverseTopRows V * V.transpose).submatrix id Sum.inr) 0 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · have h := congr_fun (congr_fun hVU (Sum.inl j)) (Sum.inr i)
    change (∑ k, U k (Sum.inr i) * V (Sum.inl j) k) = 0
    simpa only [Matrix.mul_apply, Matrix.one_apply, Sum.inl_ne_inr, ↓reduceIte, mul_comm] using h
  · have h := congr_fun (congr_fun hVU (Sum.inr j)) (Sum.inr i)
    change (∑ k, U k (Sum.inr i) * V (Sum.inr j) k) = (1 : Matrix κ κ R) i j
    simpa only [Matrix.mul_apply, Matrix.one_apply, Sum.inr.injEq, mul_comm, eq_comm] using h

theorem complementary_inverse_gram_identity (U V : Matrix (ι ⊕ κ) (ι ⊕ κ) R)
    (hVU : V * U = 1) :
    (inverseBottomColumns U * (inverseBottomColumns U).transpose).det =
      U.det ^ 2 * (inverseTopRows V * (inverseTopRows V).transpose).det := by
  have h₁ : (mixedInverseRows U V).det * U.det =
      (inverseBottomColumns U * (inverseBottomColumns U).transpose).det := by
    rw [← Matrix.det_mul, mixedInverseRows_mul U V hVU,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have h₂ : (mixedInverseRows U V).det * V.det =
      (inverseTopRows V * (inverseTopRows V).transpose).det := by
    rw [← Matrix.det_transpose V, ← Matrix.det_mul,
      mixedInverseRows_mul_transpose U V hVU,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hunit : V.det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
  calc
    _ = (mixedInverseRows U V).det * U.det := h₁.symm
    _ = ((mixedInverseRows U V).det * U.det) * (V.det * U.det) := by rw [hunit, mul_one]
    _ = U.det ^ 2 * ((mixedInverseRows U V).det * V.det) := by ring
    _ = _ := by rw [h₂]

theorem integer_complementary_gram_identity (U V : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    (hVU : V * U = 1) :
    (inverseBottomColumns U * (inverseBottomColumns U).transpose).det =
      (inverseTopRows V * (inverseTopRows V).transpose).det := by
  have hunit : V.det * U.det = 1 := by rw [← Matrix.det_mul, hVU, Matrix.det_one]
  have hsame : V.det = U.det := Int.eq_of_mul_eq_one hunit
  have hsquare : U.det ^ 2 = 1 := by
    calc
      U.det ^ 2 = V.det * U.det := by rw [hsame, pow_two]
      _ = 1 := hunit
  rw [complementary_inverse_gram_identity U V hVU, hsquare, one_mul]

end
end Erdos421
