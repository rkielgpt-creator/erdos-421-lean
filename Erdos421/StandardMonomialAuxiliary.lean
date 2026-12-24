module

public import Erdos421.DeterminantInterpolation
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder


@[expose] public section

/-! A standard-monomial interpolation space gives an auxiliary polynomial
which is not divisible by the original rational curve equation. This avoids
mistaking a multiple of that equation for a useful auxiliary polynomial. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset

variable {σ ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem interpolationPolynomial_support (e : ι → σ →₀ ℕ) (c : ι → ℤ) :
    ∀ t ∈ (interpolationPolynomial e c).support, ∃ j, e j = t := by
  classical
  intro t ht
  by_contra h
  have he (j : ι) : e j ≠ t := by
    intro hj
    exact h ⟨j, hj⟩
  exact (mem_support_iff.mp ht) (by simp [interpolationPolynomial, coeff_sum, he, fun j => Ne.symm (he j)])

omit [Fintype ι] [DecidableEq ι] in
theorem not_dvd_of_standard_support {R : Type*} [CommRing R] [IsDomain R]
    (m : MonomialOrder σ) {F G : MvPolynomial σ R} (hF : F ≠ 0) (hG : G ≠ 0)
    (hs : ∀ t ∈ G.support, ¬m.degree F ≤ t) : ¬F ∣ G := by
  rintro ⟨H, rfl⟩
  have hH : H ≠ 0 := by
    intro h
    exact hG (by rw [h, mul_zero])
  have hmem : m.degree (F * H) ∈ (F * H).support :=
    mem_support_iff.mpr ((MonomialOrder.coeff_degree_ne_zero_iff (m := m)).mpr hG)
  apply hs _ hmem
  rw [MonomialOrder.degree_mul (m := m) hF hH]
  exact le_self_add

theorem standard_interpolation_not_dvd (m : MonomialOrder σ)
    (F : MvPolynomial σ ℚ) (hF : F ≠ 0) (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) (hstandard : ∀ j, ¬m.degree F ≤ e j)
    {c : ι → ℤ} (hc : c ≠ 0) :
    ¬F ∣ map (Int.castRingHom ℚ) (interpolationPolynomial e c) := by
  apply not_dvd_of_standard_support m hF
  · intro h
    apply interpolationPolynomial_ne_zero e he hc
    exact map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h)
  · intro t ht
    have ht' := support_map_subset (Int.castRingHom ℚ) (interpolationPolynomial e c) ht
    obtain ⟨j, rfl⟩ := interpolationPolynomial_support e c t ht'
    exact hstandard j

theorem standard_auxiliary_polynomial_of_vanishing_minors [Fintype κ]
    (m : MonomialOrder σ) (F : MvPolynomial σ ℚ) (hF : F ≠ 0)
    (e : ι → σ →₀ ℕ) (he : Function.Injective e)
    (hstandard : ∀ j, ¬m.degree F ≤ e j) (x : κ → σ → ℤ)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (hminor : ∀ f : ι → κ, ((monomialEvaluation e x).submatrix f id).det = 0) :
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (∀ i, eval (x i) P = 0) ∧ ¬F ∣ map (Int.castRingHom ℚ) P := by
  obtain ⟨c, hc, hzero⟩ := integer_kernel_of_vanishing_minors (monomialEvaluation e x) hminor
  refine ⟨interpolationPolynomial e c, interpolationPolynomial_ne_zero e he hc,
    interpolationPolynomial_degree_le e c d hd, ?_,
    standard_interpolation_not_dvd m F hF e he hstandard hc⟩
  intro i
  rw [interpolationPolynomial_eval, hzero]
  rfl

theorem standard_auxiliary_polynomial_of_large_divisors [Fintype κ]
    (m : MonomialOrder σ) (F : MvPolynomial σ ℚ) (hF : F ≠ 0)
    (e : ι → σ →₀ ℕ) (he : Function.Injective e)
    (hstandard : ∀ j, ¬m.degree F ≤ e j) (x : κ → σ → ℤ)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (B : ℤ) (hx : ∀ i j, |x i j| ≤ B) (D : (ι → κ) → ℤ)
    (hdiv : ∀ f, D f ∣ ((monomialEvaluation e x).submatrix f id).det)
    (hlarge : ∀ f, (Nat.factorial (Fintype.card ι) : ℤ) *
      B ^ (∑ j, (e j).sum fun _ a => a) < |D f|) :
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (∀ i, eval (x i) P = 0) ∧ ¬F ∣ map (Int.castRingHom ℚ) P := by
  apply standard_auxiliary_polynomial_of_vanishing_minors m F hF e he hstandard x d hd
  intro f
  apply integer_zero_of_large_divisor (hdiv f) _ (hlarge f)
  exact monomial_evaluation_determinant_bound e (fun i => x (f i)) B
    (fun i j => hx (f i) j)

end
end Erdos421
