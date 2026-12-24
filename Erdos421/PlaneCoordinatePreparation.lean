module

public import Erdos421.PlaneLeadingDirection


@[expose] public section

/-! A shear puts any nonzero plane polynomial over an infinite field in
coordinates with full vertical degree and a nonzero constant leading coefficient.
This change is invertible and preserves total degree. -/

namespace Erdos421
noncomputable section
open Polynomial

variable {K : Type*} [Field K]

theorem rayPolynomial_eq_shear_specialization (t : K) (F : MvPolynomial (Fin 2) K) :
    rayPolynomial t F =
      (planeAsBivariate (planeShear t F)).map (evalRingHom 0) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [rayPolynomial, planeShear, planeAsBivariate]
  | add F G hF hG => simp only [map_add, hF, hG, Polynomial.map_add]
  | mul_X F i hF =>
    simp only [map_mul, Polynomial.map_mul, hF]
    congr 1
    fin_cases i <;> simp [rayPolynomial, planeShear, planeAsBivariate]

theorem full_degree_shear (t : K) (F : MvPolynomial (Fin 2) K)
    (ht : (rayPolynomial t F).coeff F.totalDegree ≠ 0) :
    (planeAsBivariate (planeShear t F)).natDegree = F.totalDegree := by
  apply le_antisymm
  · have h := bivariateDegreeLE_natDegree (planeAsBivariate_degreeLE (planeShear t F))
    simpa only [planeShear_totalDegree] using h
  · have h := le_natDegree_of_ne_zero ht
    rw [rayPolynomial_eq_shear_specialization] at h
    exact h.trans natDegree_map_le

theorem constant_leading_shear_of_full_direction
    (t : K) (F : MvPolynomial (Fin 2) K)
    (ht : (rayPolynomial t F).coeff F.totalDegree ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      (planeAsBivariate (planeShear t F)).natDegree = F.totalDegree ∧
      (planeAsBivariate (planeShear t F)).leadingCoeff = C c := by
  let H := planeAsBivariate (planeShear t F)
  have hH0 : H ≠ 0 := by
    intro hzero
    apply ht
    rw [rayPolynomial_eq_shear_specialization, show planeAsBivariate (planeShear t F) = 0 from hzero,
      Polynomial.map_zero, coeff_zero]
  have hD : H.natDegree = F.totalDegree := full_degree_shear t F ht
  have hHweight : BivariateDegreeLE H F.totalDegree := by
    simpa only [H, planeShear_totalDegree] using planeAsBivariate_degreeLE (planeShear t F)
  have hweight := hHweight H.natDegree
    (by simpa only [coeff_natDegree, leadingCoeff_ne_zero] using hH0)
  have hleaddeg : H.leadingCoeff.natDegree = 0 := by
    rw [coeff_natDegree] at hweight
    omega
  have hlead : H.leadingCoeff = C (H.leadingCoeff.coeff 0) :=
    eq_C_of_natDegree_eq_zero hleaddeg
  refine ⟨H.leadingCoeff.coeff 0, ?_, hD, hlead⟩
  intro hz
  exact (leadingCoeff_ne_zero.mpr hH0) (by rw [hlead, hz, C_0])

theorem exists_constant_leading_shear [Infinite K]
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0) :
    ∃ t c : K, c ≠ 0 ∧
      (planeAsBivariate (planeShear t F)).natDegree = F.totalDegree ∧
      (planeAsBivariate (planeShear t F)).leadingCoeff = C c := by
  obtain ⟨t, ht⟩ := exists_full_degree_direction F hF
  exact ⟨t, constant_leading_shear_of_full_direction t F ht⟩

theorem exists_constant_leading_shear_of_card
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (hcard : (F.totalDegree : Cardinal) < Cardinal.mk K) :
    ∃ t c : K, c ≠ 0 ∧
      (planeAsBivariate (planeShear t F)).natDegree = F.totalDegree ∧
      (planeAsBivariate (planeShear t F)).leadingCoeff = C c := by
  obtain ⟨t, ht⟩ := exists_full_degree_direction_of_card F hF hcard
  exact ⟨t, constant_leading_shear_of_full_direction t F ht⟩

end
end Erdos421
