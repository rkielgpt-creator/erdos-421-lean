module

public import Erdos421.NoLine
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring


@[expose] public section

namespace Erdos421
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The separated-variable equation, with the outer variable representing y. -/
def separatedPolynomial (F G : K[X]) : K[X][X] := C F - G.map C

/-- An arbitrary affine linear polynomial in the two coordinates. -/
def affineEquation (a b c : K) : K[X][X] := C (affine a c) + C (C b) * X

/-- Substitution of an affine parameterization into a bivariate polynomial. -/
def affineSubstitution (a b c d : K) : K[X][X] →+* K[X] :=
  eval₂RingHom (compRingHom (affine a b)) (affine c d)

theorem affineSubstitution_separated (F G : K[X]) (a b c d : K) :
    affineSubstitution a b c d (separatedPolynomial F G) =
      F.comp (affine a b) - G.comp (affine c d) := by
  have hC : (compRingHom (affine a b)).comp C = (C : K →+* K[X]) := by
    ext z
    simp
  simp only [affineSubstitution, separatedPolynomial, map_sub, coe_eval₂RingHom,
    eval₂_C, coe_compRingHom_apply, eval₂_map, hC]
  rfl

theorem affineSubstitution_equation (a b c u v w z : K) :
    affineSubstitution u v w z (affineEquation a b c) =
      affine (a * u + b * w) (a * v + b * z + c) := by
  simp only [affineSubstitution, affineEquation, map_add, map_mul, coe_eval₂RingHom,
    eval₂_C, eval₂_X, coe_compRingHom_apply, affine, add_comp, mul_comp, C_comp, X_comp]
  ring

/-- No nonconstant affine linear polynomial divides the collision polynomial.
This strengthens the parametric no-line statement to a factor statement. -/
theorem separatedPolynomial_no_linear_factor {F G : K[X]}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree)
    (a b c : K) (hdir : a ≠ 0 ∨ b ≠ 0) :
    ¬ affineEquation a b c ∣ separatedPolynomial F G := by
  intro hdvd
  by_cases hb : b = 0
  · have ha := hdir.resolve_right (by simp only [hb, ne_eq, not_true_eq_false, not_false_eq_true])
    let φ := affineSubstitution 0 (-c / a) 1 0
    have hz : φ (affineEquation a b c) = 0 := by
      dsimp [φ]
      rw [affineSubstitution_equation, hb]
      have heq : a * (-c / a) + (0 : K) * 0 + c = 0 := by field_simp; ring
      rw [show a * 0 + (0 : K) * 1 = 0 by ring, heq]
      simp [affine]
    have hm := φ.map_dvd hdvd
    change φ (affineEquation a b c) ∣ φ (separatedPolynomial F G) at hm
    rw [hz, zero_dvd_iff] at hm
    rw [affineSubstitution_separated] at hm
    exact no_affine_line hG hdeg 0 (-c / a) 1 0 (Or.inr one_ne_zero) hm
  · let φ := affineSubstitution 1 0 (-a / b) (-c / b)
    have hz : φ (affineEquation a b c) = 0 := by
      dsimp [φ]
      rw [affineSubstitution_equation]
      have heq : a * 1 + b * (-a / b) = 0 := by field_simp; ring
      have heq' : a * 0 + b * (-c / b) + c = 0 := by field_simp; ring
      rw [heq, heq']
      simp [affine]
    have hm := φ.map_dvd hdvd
    change φ (affineEquation a b c) ∣ φ (separatedPolynomial F G) at hm
    rw [hz, zero_dvd_iff] at hm
    rw [affineSubstitution_separated] at hm
    exact no_affine_line hG hdeg 1 0 (-a / b) (-c / b) (Or.inl one_ne_zero) hm

/-- Uniformly in the gap size, every pinned collision polynomial excludes
nonconstant affine linear factors over every coefficient field. -/
theorem pinnedPolynomial_no_linear_factor (k₁ k₂ m g : ℕ) (hm : 0 < m)
    (hkm : m < k₁ + k₂) (a b c : K) (hdir : a ≠ 0 ∨ b ≠ 0) :
    ¬ affineEquation a b c ∣ separatedPolynomial
      (linearProduct (lowerOffsets (K := K) k₁ k₂ g))
      (linearProduct (upperOffsets (K := K) m)) := by
  apply separatedPolynomial_no_linear_factor _ _ a b c hdir
  · simpa [linearProduct_natDegree, upperOffsets] using hm
  · simpa [linearProduct_natDegree, lowerOffsets, upperOffsets] using hkm

end
end Erdos421
