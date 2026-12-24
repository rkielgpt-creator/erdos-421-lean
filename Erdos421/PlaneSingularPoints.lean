module

public import Erdos421.PlaneDerivatives
public import Erdos421.PlaneIntersectionBound
public import Erdos421.PlaneFactors


@[expose] public section

/-! A degree-product bound on singular points of an irreducible plane curve.
The characteristic and field-size conditions are discharged over the rationals
and over prime fields whose characteristic exceeds the degree. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]

theorem plane_singular_point_bound_of_card {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) K) (hF : Irreducible F)
    (hdegree : (F.totalDegree : K) ≠ 0)
    (hcard : (F.totalDegree : Cardinal) < Cardinal.mk K)
    (x : ι → Fin 2 → K) (hinj : Function.Injective x)
    (hroot : ∀ i, eval (x i) F = 0)
    (hsingular : ∀ i j, eval (x i) (pderiv j F) = 0) :
    Fintype.card ι ≤ F.totalDegree * (F.totalDegree - 1) := by
  obtain ⟨j, hj⟩ := exists_nonzero_plane_pderiv F hF.ne_zero hdegree
  have hpos := irreducible_plane_totalDegree_pos hF
  have hderiv := plane_pderiv_totalDegree_le F j
  have hlt : (pderiv j F).totalDegree < F.totalDegree :=
    hderiv.trans_lt (by omega)
  have hnot := plane_not_dvd_of_totalDegree_lt_of_card F (pderiv j F)
    hF.ne_zero hj hlt hcard
  exact (plane_intersection_bound F hF (pderiv j F) hnot x hinj hroot
    (fun i => hsingular i j)).trans (Nat.mul_le_mul_left F.totalDegree hderiv)

theorem rational_plane_singular_point_bound {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) ℚ) (hF : Irreducible F)
    (x : ι → Fin 2 → ℚ) (hinj : Function.Injective x)
    (hroot : ∀ i, eval (x i) F = 0)
    (hsingular : ∀ i j, eval (x i) (pderiv j F) = 0) :
    Fintype.card ι ≤ F.totalDegree * (F.totalDegree - 1) := by
  apply plane_singular_point_bound_of_card F hF _ _ x hinj hroot hsingular
  · exact_mod_cast (Nat.ne_of_gt (irreducible_plane_totalDegree_pos hF))
  · exact (Cardinal.natCast_lt_aleph0).trans_le (Cardinal.aleph0_le_mk ℚ)

theorem prime_field_singular_points_card_le
    (p : ℕ) [Fact p.Prime] (F : MvPolynomial (Fin 2) (ZMod p))
    (hF : Irreducible F) (hp : F.totalDegree < p) :
    (univ.filter fun x : Fin 2 → ZMod p =>
      eval x F = 0 ∧ ∀ j, eval x (pderiv j F) = 0).card ≤
      F.totalDegree * (F.totalDegree - 1) := by
  let S := univ.filter fun x : Fin 2 → ZMod p =>
    eval x F = 0 ∧ ∀ j, eval x (pderiv j F) = 0
  have hdegree : (F.totalDegree : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (irreducible_plane_totalDegree_pos hF) hp
  have hcard : (F.totalDegree : Cardinal) < Cardinal.mk (ZMod p) := by
    simpa only [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt] using hp
  have h := plane_singular_point_bound_of_card F hF hdegree hcard
    (fun x : S => x.val) Subtype.val_injective
    (fun x => (mem_filter.mp x.property).2.1)
    (fun x => (mem_filter.mp x.property).2.2)
  simpa only [S, Fintype.card_coe] using h

end
end Erdos421
