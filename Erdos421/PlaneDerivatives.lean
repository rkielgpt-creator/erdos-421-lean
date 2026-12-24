module

public import Erdos421.PlaneCoordinatePreparation
public import Mathlib.Algebra.MvPolynomial.PDeriv


@[expose] public section

/-! Degree and nonvanishing facts for plane partial derivatives. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]

theorem plane_pderiv_totalDegree_le (F : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
  have hsum : pderiv i F = ∑ s ∈ F.support, pderiv i (monomial s (F.coeff s)) := by
    conv_lhs => rw [as_sum F]
    simp only [map_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  by_cases hi : s i = 0
  · simp [hi]
  · apply (totalDegree_monomial_le _ _).trans
    have h := le_totalDegree hs
    rw [plane_exponent_sum] at h
    change ((s - Finsupp.single i 1).sum fun _ a => a) ≤ F.totalDegree - 1
    rw [plane_exponent_sum]
    fin_cases i <;> norm_num [Finsupp.tsub_apply, Finsupp.single_apply] at hi ⊢ <;> omega

theorem plane_coeff_X_mul_pderiv (F : MvPolynomial (Fin 2) K)
    (i : Fin 2) (s : Fin 2 →₀ ℕ) :
    (X i * pderiv i F).coeff s = (s i : K) * F.coeff s := by
  have hsum : X i * pderiv i F =
      ∑ q ∈ F.support, q i • monomial q (F.coeff q) := by
    conv_lhs => rw [as_sum F]
    simp only [map_sum, mul_sum, X_mul_pderiv_monomial]
  rw [hsum, coeff_sum]
  simp only [smul_monomial, coeff_monomial, nsmul_eq_mul]
  by_cases hs : s ∈ F.support
  · rw [sum_eq_single s]
    · simp
    · intro q _ hq
      simp [coeff_monomial, Ne.symm hq]
    · exact fun h => (h hs).elim
  · have hz : F.coeff s = 0 := notMem_support_iff.mp hs
    rw [hz, mul_zero]
    apply sum_eq_zero
    intro q hq
    have hqs : q ≠ s := by intro h; exact hs (h ▸ hq)
    simp [coeff_monomial, Ne.symm hqs]

theorem exists_nonzero_plane_pderiv (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (hdegree : (F.totalDegree : K) ≠ 0) :
    ∃ i : Fin 2, pderiv i F ≠ 0 := by
  obtain ⟨s, hs, hD⟩ := Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hF) (fun s => s.sum fun _ a => a)
  have hD' : s 0 + s 1 = F.totalDegree := by
    simpa only [totalDegree, plane_exponent_sum] using hD.symm
  by_contra h
  push_neg at h
  have hcoeff : F.coeff s ≠ 0 := mem_support_iff.mp hs
  have hi (i : Fin 2) : (s i : K) = 0 := by
    have hc := plane_coeff_X_mul_pderiv F i s
    rw [h i, mul_zero] at hc
    simp at hc
    exact hc.resolve_right hcoeff
  apply hdegree
  rw [← hD', Nat.cast_add, hi 0, hi 1, add_zero]

theorem plane_not_dvd_of_totalDegree_lt_of_card
    (F G : MvPolynomial (Fin 2) K) (hF : F ≠ 0) (hG : G ≠ 0)
    (hlt : G.totalDegree < F.totalDegree)
    (hcard : (F.totalDegree : Cardinal) < Cardinal.mk K) : ¬F ∣ G := by
  obtain ⟨t, ht⟩ := exists_full_degree_direction_of_card F hF hcard
  let e := (planeShearEquiv t).trans (planeBivariateEquiv (K := K))
  have he (P : MvPolynomial (Fin 2) K) : e P = planeAsBivariate (planeShear t P) := rfl
  have hD : (e F).natDegree = F.totalDegree := full_degree_shear t F ht
  have hG' : e G ≠ 0 := by
    intro hz
    exact hG (e.injective (by simpa only [map_zero] using hz))
  intro hdiv
  have hle := Polynomial.natDegree_le_of_dvd (e.toRingHom.map_dvd hdiv) hG'
  change (e F).natDegree ≤ (e G).natDegree at hle
  rw [hD] at hle
  have hdeg : (e G).natDegree ≤ G.totalDegree := by
    have h := bivariateDegreeLE_natDegree (planeAsBivariate_degreeLE (planeShear t G))
    simpa only [he, planeShear_totalDegree] using h
  exact (not_le_of_gt hlt) (hle.trans hdeg)

end
end Erdos421
