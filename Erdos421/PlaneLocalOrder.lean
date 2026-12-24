module
public import Erdos421.PortCompat

public import Erdos421.PlaneCoordinatePreparation


@[expose] public section

/-! The order at the origin is the least total degree of a nonzero
coefficient. Over a field with more than that many elements, a direction
realizes this order on a line. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

def planeOrder {R : Type*} [CommRing R] (F : MvPolynomial (Fin 2) R) : ℕ :=
  if h : F.support.Nonempty then F.support.inf' h (fun s => s 0 + s 1) else 0

theorem planeOrder_le_weight {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (s : Fin 2 →₀ ℕ) (hs : s ∈ F.support) :
    planeOrder F ≤ s 0 + s 1 := by
  rw [planeOrder, dif_pos ⟨s, hs⟩]
  exact inf'_le _ hs

theorem planeOrder_attained {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (hF : F ≠ 0) :
    ∃ s ∈ F.support, s 0 + s 1 = planeOrder F := by
  have hs := support_nonempty.mpr hF
  obtain ⟨s, hsF, h⟩ := exists_mem_eq_inf' hs (fun s => s 0 + s 1)
  exact ⟨s, hsF, by simpa only [planeOrder, dif_pos hs] using h.symm⟩

theorem planeOrder_le_totalDegree {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) : planeOrder F ≤ F.totalDegree := by
  by_cases hF : F = 0
  · simp [hF, planeOrder]
  · obtain ⟨s, hs, h⟩ := planeOrder_attained F hF
    rw [← h, ← plane_exponent_sum]
    exact le_totalDegree hs

theorem planeOrder_pos_of_constant_zero {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (hF : F ≠ 0) (hzero : F.coeff 0 = 0) :
    0 < planeOrder F := by
  obtain ⟨s, hs, h⟩ := planeOrder_attained F hF
  rw [← h]
  by_contra hn
  have hs0 : s = 0 := by
    ext i
    fin_cases i
    · change s 0 = 0
      omega
    · change s 1 = 0
      omega
  exact (mem_support_iff.mp hs) (by rw [hs0, hzero])

variable {K : Type*} [Field K]

def slopeOrderPolynomial (F : MvPolynomial (Fin 2) K) (μ : ℕ) : Polynomial K :=
  ∑ s ∈ F.support, if s 0 + s 1 = μ then Polynomial.monomial (s 0) (F.coeff s) else 0

theorem slopeOrderPolynomial_coeff (F : MvPolynomial (Fin 2) K) (μ : ℕ)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ F.support) (hμ : s 0 + s 1 = μ) :
    (slopeOrderPolynomial F μ).coeff (s 0) = F.coeff s := by
  rw [slopeOrderPolynomial, Polynomial.finset_sum_coeff, sum_eq_single s]
  · simp [hμ]
  · intro q hq hqs
    by_cases hqμ : q 0 + q 1 = μ
    · have hq0 : q 0 ≠ s 0 := by
        intro h
        apply hqs
        ext i
        fin_cases i
        · exact h
        · change q 1 = s 1
          omega
      simp [hqμ, hq0, Polynomial.coeff_monomial_apply]
    · simp [hqμ]
  · exact fun h => (h hs).elim

theorem slopeOrderPolynomial_ne_zero (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0) :
    slopeOrderPolynomial F (planeOrder F) ≠ 0 := by
  obtain ⟨s, hs, h⟩ := planeOrder_attained F hF
  intro hz
  have hc := slopeOrderPolynomial_coeff F (planeOrder F) s hs h
  rw [hz, Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hs) hc.symm

theorem slopeOrderPolynomial_natDegree_le (F : MvPolynomial (Fin 2) K) (μ : ℕ) :
    (slopeOrderPolynomial F μ).natDegree ≤ μ := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  split_ifs with h
  · exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · simp

theorem rayPolynomial_coeff_order (t : K) (F : MvPolynomial (Fin 2) K) (μ : ℕ) :
    (rayPolynomial t F).coeff μ = (slopeOrderPolynomial F μ).eval t := by
  have hsum : rayPolynomial t F = ∑ s ∈ F.support, rayPolynomial t (monomial s (F.coeff s)) := by
    conv_lhs => rw [as_sum F]
    simp only [map_sum]
  rw [hsum, Polynomial.finset_sum_coeff, slopeOrderPolynomial, Polynomial.eval_finset_sum]
  apply sum_congr rfl
  intro s _
  rw [rayPolynomial_monomial, Polynomial.coeff_monomial_apply]
  by_cases h : s 0 + s 1 = μ
  · rw [if_pos h.symm, if_pos h, Polynomial.eval_monomial]
  · rw [if_neg (Ne.symm h), if_neg h, Polynomial.eval_zero]

theorem rayPolynomial_coeff_below_order (t : K) (F : MvPolynomial (Fin 2) K)
    (j : ℕ) (hj : j < planeOrder F) : (rayPolynomial t F).coeff j = 0 := by
  rw [rayPolynomial_coeff_order, slopeOrderPolynomial, Polynomial.eval_finset_sum]
  apply sum_eq_zero
  intro s hs
  have h := planeOrder_le_weight F s hs
  simp [show s 0 + s 1 ≠ j by omega]

theorem exists_local_order_direction_of_card (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (hcard : (planeOrder F : Cardinal) < Cardinal.mk K) :
    ∃ t : K, (rayPolynomial t F).coeff (planeOrder F) ≠ 0 ∧
      ∀ j < planeOrder F, (rayPolynomial t F).coeff j = 0 := by
  have hdeg : ((slopeOrderPolynomial F (planeOrder F)).natDegree : Cardinal) ≤ planeOrder F := by
    exact_mod_cast slopeOrderPolynomial_natDegree_le F (planeOrder F)
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card
    (slopeOrderPolynomial F (planeOrder F)) (slopeOrderPolynomial_ne_zero F hF)
    (hdeg.trans_lt hcard)
  exact ⟨t, by rwa [rayPolynomial_coeff_order], fun j hj => rayPolynomial_coeff_below_order t F j hj⟩

end
end Erdos421
