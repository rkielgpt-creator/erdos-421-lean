module

public import Erdos421.DeterminantKernel
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD


@[expose] public section

/-! The gcd of maximal minors, including its invariance under integer
changes of generators. All column selections are included; selections
with repeated columns have determinant zero and do not affect the gcd. -/

namespace Erdos421
noncomputable section
open Matrix Finset
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]

def maximalMinorGcd (A : Matrix ι κ ℤ) : ℕ :=
  univ.gcd (fun f : ι → κ => (A.submatrix id f).det.natAbs)

theorem maximalMinorGcd_dvd_minor (A : Matrix ι κ ℤ) (f : ι → κ) :
    (maximalMinorGcd A : ℤ) ∣ (A.submatrix id f).det :=
  Int.natCast_dvd.mpr (gcd_dvd (mem_univ f))

theorem dvd_maximalMinorGcd_iff (d : ℕ) (A : Matrix ι κ ℤ) :
    d ∣ maximalMinorGcd A ↔ ∀ f : ι → κ, (d : ℤ) ∣ (A.submatrix id f).det := by
  simp only [maximalMinorGcd, Finset.dvd_gcd_iff, mem_univ, forall_const, Int.natCast_dvd]

theorem maximalMinorGcd_eq_zero_iff (A : Matrix ι κ ℤ) :
    maximalMinorGcd A = 0 ↔ ∀ f : ι → κ, (A.submatrix id f).det = 0 := by
  simp only [maximalMinorGcd, Finset.gcd_eq_zero_iff, mem_univ, forall_const, Int.natAbs_eq_zero]

theorem maximalMinorGcd_pos_iff (A : Matrix ι κ ℤ) :
    0 < maximalMinorGcd A ↔ ∃ f : ι → κ, (A.submatrix id f).det ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, maximalMinorGcd_eq_zero_iff, not_forall]

omit [Fintype ι] [DecidableEq ι] [Fintype τ] in
theorem minor_submatrix_mul (A : Matrix ι κ ℤ) (B : Matrix κ τ ℤ) (f : ι → τ) :
    (A * B).submatrix id f = A * B.submatrix id f := by
  simpa only [submatrix_id_id] using
    Matrix.submatrix_mul A B id id f Function.bijective_id

theorem dvd_determinant_rectangular_product (d : ℤ) (A : Matrix ι κ ℤ)
    (B : Matrix κ ι ℤ) (h : ∀ f : ι → κ, d ∣ (A.submatrix id f).det) :
    d ∣ (A * B).det := by
  rw [determinant_rectangular_product]
  exact dvd_sum (fun f _ => dvd_mul_of_dvd_left (h f) _)

theorem maximalMinorGcd_mul_right_dvd (A : Matrix ι κ ℤ) (B : Matrix κ τ ℤ) :
    maximalMinorGcd A ∣ maximalMinorGcd (A * B) := by
  apply (dvd_maximalMinorGcd_iff _ _).mpr
  intro f
  rw [minor_submatrix_mul]
  exact dvd_determinant_rectangular_product _ A _ (maximalMinorGcd_dvd_minor A)

theorem maximalMinorGcd_one : maximalMinorGcd (1 : Matrix ι ι ℤ) = 1 := by
  apply Nat.dvd_one.mp
  have h := maximalMinorGcd_dvd_minor (1 : Matrix ι ι ℤ) id
  simpa only [submatrix_id_id, det_one, Int.natCast_dvd, Int.natAbs_one] using h

theorem maximalMinorGcd_mul_left (U : Matrix ι ι ℤ) (A : Matrix ι κ ℤ) :
    maximalMinorGcd (U * A) = U.det.natAbs * maximalMinorGcd A := by
  simp only [maximalMinorGcd, minor_submatrix_mul, det_mul, Int.natAbs_mul,
    Finset.gcd_mul_left, normalize_eq]

theorem maximalMinorGcd_square (A : Matrix ι ι ℤ) : maximalMinorGcd A = A.det.natAbs := by
  have h := maximalMinorGcd_mul_left A (1 : Matrix ι ι ℤ)
  simpa only [mul_one, maximalMinorGcd_one] using h

theorem maximalMinorGcd_eq_of_mutual_factorization (A : Matrix ι κ ℤ)
    (B : Matrix ι τ ℤ) (C : Matrix τ κ ℤ) (D : Matrix κ τ ℤ)
    (hA : A = B * C) (hB : B = A * D) : maximalMinorGcd A = maximalMinorGcd B := by
  apply Nat.dvd_antisymm
  · rw [hB]
    exact maximalMinorGcd_mul_right_dvd A D
  · rw [hA]
    exact maximalMinorGcd_mul_right_dvd B C

theorem maximalMinorGcd_mul_unimodular (A : Matrix ι κ ℤ)
    (U V : Matrix κ κ ℤ) (hUV : U * V = 1) :
    maximalMinorGcd (A * U) = maximalMinorGcd A := by
  apply maximalMinorGcd_eq_of_mutual_factorization (A * U) A U V rfl
  rw [Matrix.mul_assoc, hUV, Matrix.mul_one]

theorem maximalMinorGcd_eq_one_of_right_inverse (A : Matrix ι κ ℤ)
    (B : Matrix κ ι ℤ) (hAB : A * B = 1) : maximalMinorGcd A = 1 := by
  have h := maximalMinorGcd_mul_right_dvd A B
  rw [hAB, maximalMinorGcd_one] at h
  exact Nat.dvd_one.mp h

end
end Erdos421
