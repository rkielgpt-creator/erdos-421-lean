module

public import Erdos421.ResidueMultiplicityCount
public import Erdos421.PlaneSingularPoints


@[expose] public section

/-! Local multiplicity is zero off the curve and one at a nonsingular
point. Summation reduces the weighted point estimate to an ordinary point
count and the already proved degree-product bound on singular points. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]

theorem planeTranslation_pderiv (a : Fin 2 → K) (F : MvPolynomial (Fin 2) K)
    (j : Fin 2) : pderiv j (planeTranslation a F) = planeTranslation a (pderiv j F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeTranslation, pderiv_C]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, pderiv_mul, map_add, hF]
    by_cases h : i = j
    · subst i
      simp [planeTranslation, pderiv_C]
    · simp [planeTranslation, pderiv_C, h]

theorem plane_pderiv_constant (F : MvPolynomial (Fin 2) K) (j : Fin 2) :
    (pderiv j F).coeff 0 = F.coeff (Finsupp.single j 1) := by
  have h := plane_coeff_X_mul_pderiv F j (Finsupp.single j 1)
  have hx := coeff_X_mul 0 j (pderiv j F)
  rw [add_zero] at hx
  simpa only [hx, Finsupp.single_eq_same, Nat.cast_one, one_mul] using h

theorem planeTranslation_linear_coeff (a : Fin 2 → K) (F : MvPolynomial (Fin 2) K)
    (j : Fin 2) : (planeTranslation a F).coeff (Finsupp.single j 1) = eval a (pderiv j F) := by
  rw [← plane_pderiv_constant, planeTranslation_pderiv, planeTranslation_constant]

def planePointMultiplicity (F : MvPolynomial (Fin 2) K) (a : Fin 2 → K) : ℕ :=
  planeOrder (planeTranslation a F)

theorem planePointMultiplicity_le_degree (F : MvPolynomial (Fin 2) K) (a : Fin 2 → K) :
    planePointMultiplicity F a ≤ F.totalDegree :=
  (planeOrder_le_totalDegree _).trans (planeTranslation_degree_le a F)

theorem planePointMultiplicity_off_curve (F : MvPolynomial (Fin 2) K) (a : Fin 2 → K)
    (ha : eval a F ≠ 0) : planePointMultiplicity F a = 0 := by
  have h : (0 : Fin 2 →₀ ℕ) ∈ (planeTranslation a F).support :=
    mem_support_iff.mpr (by rwa [planeTranslation_constant])
  have hh := planeOrder_le_weight (planeTranslation a F) 0 h
  exact Nat.eq_zero_of_le_zero hh

theorem planePointMultiplicity_nonsingular (F : MvPolynomial (Fin 2) K) (a : Fin 2 → K)
    (ha : eval a F = 0) (j : Fin 2) (hj : eval a (pderiv j F) ≠ 0) :
    planePointMultiplicity F a = 1 := by
  have hs : Finsupp.single j 1 ∈ (planeTranslation a F).support :=
    mem_support_iff.mpr (by rwa [planeTranslation_linear_coeff])
  have hle := planeOrder_le_weight (planeTranslation a F) (Finsupp.single j 1) hs
  have hweight : (Finsupp.single j 1 : Fin 2 →₀ ℕ) 0 + (Finsupp.single j 1) 1 = 1 := by
    fin_cases j <;> simp
  rw [hweight] at hle
  have hne : planeTranslation a F ≠ 0 := support_nonempty.mp ⟨_, hs⟩
  have hpos := planeOrder_pos_of_constant_zero _ hne (by rwa [planeTranslation_constant])
  exact Nat.le_antisymm hle hpos

theorem sum_planePointMultiplicity_le [Fintype K] (F : MvPolynomial (Fin 2) K) :
    (∑ a : Fin 2 → K, planePointMultiplicity F a) ≤
      (univ.filter fun a : Fin 2 → K => eval a F = 0).card +
      F.totalDegree * (univ.filter fun a : Fin 2 → K =>
        eval a F = 0 ∧ ∀ j, eval a (pderiv j F) = 0).card := by
  have hlocal (a : Fin 2 → K) : planePointMultiplicity F a ≤
      (if eval a F = 0 then 1 else 0) + F.totalDegree *
      (if eval a F = 0 ∧ ∀ j, eval a (pderiv j F) = 0 then 1 else 0) := by
    by_cases ha : eval a F = 0
    · by_cases hj : ∀ j, eval a (pderiv j F) = 0
      · simp only [ha, hj, forall_const, and_self, if_true, mul_one]
        exact (planePointMultiplicity_le_degree F a).trans (Nat.le_add_left _ _)
      · push_neg at hj
        obtain ⟨j, hj⟩ := hj
        rw [planePointMultiplicity_nonsingular F a ha j hj]
        simp [ha, show ¬∀ j, eval a (pderiv j F) = 0 from fun h => hj (h j)]
    · simp [ha, planePointMultiplicity_off_curve F a ha]
  have h := sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin 2 → K))) => hlocal a)
  simpa only [sum_add_distrib, ← mul_sum, ← card_filter] using h

theorem prime_field_weighted_point_bound (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) (ZMod p)) (hF : Irreducible F) (hp : F.totalDegree < p) :
    (∑ a : Fin 2 → ZMod p, planePointMultiplicity F a) ≤
      (univ.filter fun a : Fin 2 → ZMod p => eval a F = 0).card +
      F.totalDegree * (F.totalDegree * (F.totalDegree - 1)) := by
  apply (sum_planePointMultiplicity_le F).trans
  convert Nat.add_le_add_left
    (Nat.mul_le_mul_left F.totalDegree (prime_field_singular_points_card_le p F hF hp))
    (univ.filter fun a : Fin 2 → ZMod p => eval a F = 0).card using 1
  apply congrArg₂ (fun u v : ℕ => u + v)
  · apply congrArg Finset.card
    ext a
    simp
  · apply congrArg (fun n : ℕ => F.totalDegree * n)
    apply congrArg Finset.card
    ext a
    simp

end
end Erdos421
