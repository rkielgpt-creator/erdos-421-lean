module

public import Erdos421.IntersectionNormDegree
public import Mathlib.LinearAlgebra.FreeModule.Norm
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Polynomial.UniqueFactorization


@[expose] public section

/-! Intersection bounds for a monic irreducible plane curve and a polynomial
not divisible by its equation. Distinct intersection points give distinct
algebra homomorphisms from the quotient by the two equations. -/

namespace Erdos421
noncomputable section
open Polynomial

variable {K : Type*} [Field K]

def adjoinRootPlaneEval (F : Polynomial (Polynomial K)) (x y : K)
    (hF : F.evalEval x y = 0) : AdjoinRoot F →ₐ[K] K :=
  { AdjoinRoot.lift (evalRingHom x) y (by simpa only [eval₂_evalRingHom] using hF) with
    commutes' := by
      intro r
      change AdjoinRoot.lift (evalRingHom x) y _ (AdjoinRoot.of F (C r)) = r
      rw [AdjoinRoot.lift_of]
      exact eval_C }

theorem adjoinRootPlaneEval_mk (F G : Polynomial (Polynomial K)) (x y : K)
    (hF : F.evalEval x y = 0) :
    adjoinRootPlaneEval F x y hF (AdjoinRoot.mk F G) = G.evalEval x y := by
  change (AdjoinRoot.lift (evalRingHom x) y
    (by simpa only [eval₂_evalRingHom] using hF) (AdjoinRoot.mk F G)) = _
  rw [AdjoinRoot.lift_mk, eval₂_evalRingHom]

def intersectionPointHom (F G : Polynomial (Polynomial K)) (x y : K)
    (hF : F.evalEval x y = 0) (hG : G.evalEval x y = 0) :
    (AdjoinRoot F ⧸ Ideal.span {AdjoinRoot.mk F G}) →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (adjoinRootPlaneEval F x y hF) (by
    intro z hz
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, adjoinRootPlaneEval_mk, hG, zero_mul])

theorem intersectionPointHom_apply (F G H : Polynomial (Polynomial K)) (x y : K)
    (hF : F.evalEval x y = 0) (hG : G.evalEval x y = 0) :
    intersectionPointHom F G x y hF hG
      (Ideal.Quotient.mk _ (AdjoinRoot.mk F H)) = H.evalEval x y := by
  unfold intersectionPointHom
  rw [Ideal.Quotient.liftₐ_apply]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
  exact adjoinRootPlaneEval_mk F H x y hF

theorem bivariate_intersection_card_le_norm {ι : Type*} [Fintype ι]
    (F : Polynomial (Polynomial K)) (hF : F.Monic) (hprime : Prime F)
    (G : Polynomial (Polynomial K)) (hG : ¬F ∣ G)
    (x y : ι → K) (hinj : Function.Injective (fun i => (x i, y i)))
    (hx : ∀ i, F.evalEval (x i) (y i) = 0)
    (hy : ∀ i, G.evalEval (x i) (y i) = 0) :
    Fintype.card ι ≤ (Algebra.norm (Polynomial K) (AdjoinRoot.mk F G)).natDegree := by
  letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hprime
  let b := (AdjoinRoot.powerBasis' hF).basis
  let I : Ideal (AdjoinRoot F) := Ideal.span {AdjoinRoot.mk F G}
  have hG0 : AdjoinRoot.mk F G ≠ 0 := AdjoinRoot.mk_eq_zero.not.mpr hG
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hG0
  letI (i : Fin F.natDegree) : Module.Finite K
      (Polynomial K ⧸ Ideal.span {I.smithCoeffs b hI i}) :=
    (AdjoinRoot.powerBasis (I.smithCoeffs_ne_zero b hI i)).finite
  letI : Module.Finite K (AdjoinRoot F ⧸ I) :=
    Module.Finite.equiv ((Ideal.quotientEquivDirectSum K b hI).trans
      (DirectSum.linearEquivFunOnFintype K _ _)).symm
  let φ : ι → (AdjoinRoot F ⧸ I) →ₐ[K] K :=
    fun i => intersectionPointHom F G (x i) (y i) (hx i) (hy i)
  have hφ : Function.Injective φ := by
    intro i j hij
    apply hinj
    apply Prod.ext
    · have h := congrArg (fun f : (AdjoinRoot F ⧸ I) →ₐ[K] K =>
        f (Ideal.Quotient.mk I (AdjoinRoot.mk F (C X)))) hij
      simpa only [φ, I, intersectionPointHom_apply, evalEval_C, eval_X] using h
    · have h := congrArg (fun f : (AdjoinRoot F ⧸ I) →ₐ[K] K =>
        f (Ideal.Quotient.mk I (AdjoinRoot.mk F X))) hij
      simpa only [φ, I, intersectionPointHom_apply, evalEval_X] using h
  have hcard : Fintype.card ι ≤ Nat.card ((AdjoinRoot F ⧸ I) →ₐ[K] K) := by
    simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective φ hφ
  have hdim := card_algHom_le_finrank K (AdjoinRoot F ⧸ I) K
  have hnorm := finrank_quotient_span_eq_natDegree_norm (F := K) b hG0
  exact hcard.trans (hdim.trans_eq hnorm)

theorem monic_bivariate_intersection_bound {ι : Type*} [Fintype ι]
    (F : Polynomial (Polynomial K)) (hF : F.Monic) (hirr : Irreducible F)
    (hdegree : BivariateDegreeLE F F.natDegree)
    (G : Polynomial (Polynomial K)) (hG : ¬F ∣ G)
    (e : ℕ) (hGdegree : BivariateDegreeLE G e)
    (x y : ι → K) (hinj : Function.Injective (fun i => (x i, y i)))
    (hx : ∀ i, F.evalEval (x i) (y i) = 0)
    (hy : ∀ i, G.evalEval (x i) (y i) = 0) :
    Fintype.card ι ≤ F.natDegree * e :=
  (bivariate_intersection_card_le_norm F hF hirr.prime G hG x y hinj hx hy).trans
    (bivariate_intersection_norm_degree_le F hF hdegree G e hGdegree)

theorem constant_leading_bivariate_intersection_bound {ι : Type*} [Fintype ι]
    (F : Polynomial (Polynomial K)) (hirr : Irreducible F)
    (c : K) (hc : c ≠ 0) (hlead : F.leadingCoeff = C c)
    (hdegree : BivariateDegreeLE F F.natDegree)
    (G : Polynomial (Polynomial K)) (hG : ¬F ∣ G)
    (e : ℕ) (hGdegree : BivariateDegreeLE G e)
    (x y : ι → K) (hinj : Function.Injective (fun i => (x i, y i)))
    (hx : ∀ i, F.evalEval (x i) (y i) = 0)
    (hy : ∀ i, G.evalEval (x i) (y i) = 0) :
    Fintype.card ι ≤ F.natDegree * e := by
  let a : Polynomial K := C (c⁻¹)
  let H := C a * F
  have ha : IsUnit a := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  have hH : H.Monic := by
    change H.leadingCoeff = 1
    rw [leadingCoeff_C_mul_of_isUnit ha, hlead]
    simp [a, ← map_mul, hc]
  have hHdeg : H.natDegree = F.natDegree := natDegree_C_mul_of_isUnit ha F
  have hHirr : Irreducible H :=
    (associated_unit_mul_right F (C a) (ha.map C)).irreducible_iff.mp hirr
  have hHG : ¬H ∣ G := by
    intro h
    exact hG ((dvd_mul_left F (C a)).trans h)
  have hHdegree : BivariateDegreeLE H H.natDegree := by
    rw [hHdeg]
    change BivariateDegreeLE (C a * F) F.natDegree
    rw [mul_comm]
    simpa only [a, natDegree_C, add_zero, pow_zero, mul_one] using
      bivariateDegreeLE_mul_C_X_pow hdegree a 0
  have h := monic_bivariate_intersection_bound H hH hHirr hHdegree G hHG e hGdegree
    x y hinj (fun i => by simp only [H, evalEval_mul, hx i, mul_zero]) hy
  simpa only [hHdeg] using h

end
end Erdos421
