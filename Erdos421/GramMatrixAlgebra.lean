module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Ring


@[expose] public section

/-! Determinant identities used to compare a matrix with its kernel lattice. -/

namespace Erdos421
noncomputable section
open Matrix

variable {R ι κ τ : Type*} [CommRing R]

def matrixJoinColumns (A : Matrix ι κ R) (B : Matrix ι τ R) : Matrix ι (κ ⊕ τ) R :=
  fun i => Sum.elim (A i) (B i)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixJoinColumns_gram (A : Matrix ι κ R) (B : Matrix ι τ R) :
    matrixJoinColumns A B * (matrixJoinColumns A B).transpose =
      A * A.transpose + B * B.transpose := by
  ext i j
  simp only [Matrix.mul_apply, matrixJoinColumns, Matrix.transpose_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply]

theorem matrix_gram_det_mul_left (H : Matrix ι ι R) (A : Matrix ι κ R) :
    ((H * A) * (H * A).transpose).det = H.det ^ 2 * (A * A.transpose).det := by
  rw [Matrix.transpose_mul]
  have heq : H * A * (A.transpose * H.transpose) =
      (H * (A * A.transpose)) * H.transpose := by simp only [Matrix.mul_assoc]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_gram_column_reindex (A : Matrix ι κ R) (e : τ ≃ κ) :
    A.submatrix id e * (A.submatrix id e).transpose = A * A.transpose := by
  rw [Matrix.transpose_submatrix]
  simpa only [Matrix.submatrix_id_id] using
    Matrix.submatrix_mul_equiv A A.transpose id e id

variable [DecidableEq κ]

theorem matrix_complementary_graph_gram (A : Matrix ι κ R) :
    ((matrixJoinColumns (1 : Matrix ι ι R) A) *
      (matrixJoinColumns (1 : Matrix ι ι R) A).transpose).det =
    ((matrixJoinColumns (-A.transpose) (1 : Matrix κ κ R)) *
      (matrixJoinColumns (-A.transpose) (1 : Matrix κ κ R)).transpose).det := by
  rw [matrixJoinColumns_gram, matrixJoinColumns_gram]
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [add_comm (A.transpose * A) 1, Matrix.det_one_add_mul_comm]

end
end Erdos421
