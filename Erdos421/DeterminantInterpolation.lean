module

public import Erdos421.DeterminantBounds
public import Erdos421.DeterminantKernel
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval


@[expose] public section

/-! Auxiliary integer polynomials from vanishing evaluation minors.
The point set may have arbitrarily many rows. A single polynomial vanishes on
all those points, rather than only on one square sample. -/

namespace Erdos421
noncomputable section
open MvPolynomial Matrix Finset

variable {σ ι κ : Type*} [Fintype ι] [DecidableEq ι]

def monomialEvaluation (e : ι → σ →₀ ℕ) (x : κ → σ → ℤ) : Matrix κ ι ℤ :=
  fun i j => eval (x i) (monomial (e j) 1)

def interpolationPolynomial (e : ι → σ →₀ ℕ) (c : ι → ℤ) : MvPolynomial σ ℤ :=
  ∑ j, monomial (e j) (c j)

theorem interpolationPolynomial_coeff (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) (c : ι → ℤ) (j : ι) :
    (interpolationPolynomial e c).coeff (e j) = c j := by
  classical
  simp [interpolationPolynomial, coeff_sum, he.eq_iff]

theorem interpolationPolynomial_ne_zero (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) {c : ι → ℤ} (hc : c ≠ 0) :
    interpolationPolynomial e c ≠ 0 := by
  intro hz
  apply hc
  funext j
  have h := interpolationPolynomial_coeff e he c j
  simpa [hz] using h.symm

omit [DecidableEq ι] in
theorem interpolationPolynomial_eval (e : ι → σ →₀ ℕ)
    (x : κ → σ → ℤ) (c : ι → ℤ) (i : κ) :
    eval (x i) (interpolationPolynomial e c) = (monomialEvaluation e x *ᵥ c) i := by
  simp only [interpolationPolynomial, map_sum, eval_monomial, monomialEvaluation,
    mulVec, dotProduct, one_mul]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

omit [DecidableEq ι] in
theorem interpolationPolynomial_degree_le (e : ι → σ →₀ ℕ)
    (c : ι → ℤ) (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d) :
    (interpolationPolynomial e c).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_monomial_le (e j) (c j)).trans (hd j)

theorem auxiliary_polynomial_of_vanishing_minors [Fintype κ]
    (e : ι → σ →₀ ℕ) (he : Function.Injective e) (x : κ → σ → ℤ)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (hminor : ∀ f : ι → κ, ((monomialEvaluation e x).submatrix f id).det = 0) :
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ i, eval (x i) P = 0 := by
  obtain ⟨c, hc, hzero⟩ := integer_kernel_of_vanishing_minors (monomialEvaluation e x) hminor
  refine ⟨interpolationPolynomial e c, interpolationPolynomial_ne_zero e he hc,
    interpolationPolynomial_degree_le e c d hd, ?_⟩
  intro i
  rw [interpolationPolynomial_eval, hzero]
  rfl

theorem monomial_eval_box_bound (e : σ →₀ ℕ) (x : σ → ℤ) (B : ℤ)
    (hx : ∀ j, |x j| ≤ B) :
    |eval x (monomial e (1 : ℤ))| ≤ B ^ (e.sum fun _ a => a) := by
  classical
  simp only [eval_monomial, one_mul, Finsupp.prod, Finsupp.sum, abs_prod, abs_pow]
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun j _ => pow_nonneg (abs_nonneg _) _)
    (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hx j) _)

theorem monomial_evaluation_determinant_bound (e : ι → σ →₀ ℕ)
    (x : ι → σ → ℤ) (B : ℤ) (hx : ∀ i j, |x i j| ≤ B) :
    |(monomialEvaluation e x).det| ≤
      (Nat.factorial (Fintype.card ι) : ℤ) * B ^ (∑ j, (e j).sum fun _ a => a) := by
  have h := determinant_column_bound (monomialEvaluation e x) AbsoluteValue.abs
    (fun j => B ^ ((e j).sum fun _ a => a))
    (fun i j => monomial_eval_box_bound (e j) (x i) B (hx i))
  simpa only [nsmul_eq_mul, prod_pow_eq_pow_sum, AbsoluteValue.abs_apply] using h

theorem auxiliary_polynomial_of_large_divisors [Fintype κ]
    (e : ι → σ →₀ ℕ) (he : Function.Injective e) (x : κ → σ → ℤ)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (B : ℤ) (hx : ∀ i j, |x i j| ≤ B)
    (D : (ι → κ) → ℤ)
    (hdiv : ∀ f, D f ∣ ((monomialEvaluation e x).submatrix f id).det)
    (hlarge : ∀ f, (Nat.factorial (Fintype.card ι) : ℤ) *
      B ^ (∑ j, (e j).sum fun _ a => a) < |D f|) :
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ i, eval (x i) P = 0 := by
  apply auxiliary_polynomial_of_vanishing_minors e he x d hd
  intro f
  apply integer_zero_of_large_divisor (hdiv f) _ (hlarge f)
  exact monomial_evaluation_determinant_bound e (fun i => x (f i)) B
    (fun i j => hx (f i) j)

end
end Erdos421
