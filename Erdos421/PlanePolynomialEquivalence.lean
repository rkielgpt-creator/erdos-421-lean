module

public import Erdos421.BivariateDegreeBounds
public import Erdos421.PlaneLocalDeterminants
public import Erdos421.PlaneDegree


@[expose] public section

/-! The multivariate and iterated-univariate descriptions of the plane are
isomorphic, with the first coordinate corresponding to the inner variable.
The usual total degree bounds the coefficient-weight degree used by division. -/

namespace Erdos421
noncomputable section
open Polynomial

variable {K : Type*} [Field K]

def bivariateAsPlane : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  eval₂RingHom (toMvPolynomial (0 : Fin 2)).toRingHom (MvPolynomial.X 1)

theorem bivariateAsPlane_planeAsBivariate (F : MvPolynomial (Fin 2) K) :
    bivariateAsPlane (planeAsBivariate F) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeAsBivariate, bivariateAsPlane]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    fin_cases i <;> simp [planeAsBivariate, bivariateAsPlane]

theorem planeAsBivariate_toMvPolynomial_zero (F : Polynomial K) :
    planeAsBivariate (F.toMvPolynomial (0 : Fin 2)) = C F := by
  induction F using Polynomial.induction_on with
  | C c => simp [planeAsBivariate]
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial n a => simp [planeAsBivariate, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]

theorem planeAsBivariate_bivariateAsPlane (F : Polynomial (Polynomial K)) :
    planeAsBivariate (bivariateAsPlane F) = F := by
  induction F using Polynomial.induction_on with
  | C c =>
    rw [bivariateAsPlane, coe_eval₂RingHom, eval₂_C]
    change planeAsBivariate ((toMvPolynomial 0) c) = C c
    exact planeAsBivariate_toMvPolynomial_zero c
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial n a =>
    simp only [map_mul, map_pow, bivariateAsPlane, coe_eval₂RingHom, eval₂_C, eval₂_X,
      AlgHom.coe_toRingHom, planeAsBivariate_toMvPolynomial_zero]
    simp [planeAsBivariate]
    exact planeAsBivariate_toMvPolynomial_zero a

def planeBivariateEquiv : MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  { planeAsBivariate with
    invFun := bivariateAsPlane
    left_inv := bivariateAsPlane_planeAsBivariate
    right_inv := planeAsBivariate_bivariateAsPlane }

theorem planeAsBivariate_monomial (s : Fin 2 →₀ ℕ) (a : K) :
    planeAsBivariate (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [planeAsBivariate, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_two]
    simp only [RingHom.comp_apply, if_pos rfl, ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
      ← map_pow, ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial]
    rw [C_mul_monomial, C_mul_X_pow_eq_monomial]
  · intro i
    exact pow_zero _

theorem planeAsBivariate_degreeLE (F : MvPolynomial (Fin 2) K) :
    BivariateDegreeLE (planeAsBivariate F) F.totalDegree := by
  have hsum : planeAsBivariate F =
      ∑ s ∈ F.support, planeAsBivariate (MvPolynomial.monomial s (F.coeff s)) := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    simp only [map_sum]
  rw [hsum]
  apply bivariateDegreeLE_sum
  intro s hs
  rw [planeAsBivariate_monomial]
  apply bivariateDegreeLE_mono (bivariateDegreeLE_monomial (s 0) (s 1) _)
  rw [← plane_exponent_sum]
  exact MvPolynomial.le_totalDegree hs

end
end Erdos421
