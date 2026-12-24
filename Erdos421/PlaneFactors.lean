module

public import Erdos421.PlaneNoLine
public import Mathlib.Algebra.Order.BigOperators.Group.List


@[expose] public section

namespace Erdos421
noncomputable section
open MvPolynomial UniqueFactorizationMonoid
variable {K : Type*} [Field K]

def planeFactors (P : MvPolynomial (Fin 2) K) : List (MvPolynomial (Fin 2) K) :=
  (factors P).toList

theorem planeFactors_prod_associated {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    Associated (planeFactors P).prod P := by
  simpa [planeFactors] using factors_prod hP

theorem planeFactors_irreducible {P Q : MvPolynomial (Fin 2) K}
    (hQ : Q ∈ planeFactors P) : Irreducible Q :=
  irreducible_of_factor Q (Multiset.mem_toList.mp hQ)

theorem planeFactors_dvd {P Q : MvPolynomial (Fin 2) K}
    (hQ : Q ∈ planeFactors P) : Q ∣ P :=
  dvd_of_mem_factors (Multiset.mem_toList.mp hQ)

theorem planeDegree_list_prod (L : List (MvPolynomial (Fin 2) K))
    (hL : ∀ P ∈ L, P ≠ 0) :
    planeDegree L.prod = (L.map planeDegree).sum := by
  induction L with
  | nil => simpa using planeDegree_isUnit (isUnit_one : IsUnit (1 : MvPolynomial (Fin 2) K))
  | cons P L ih =>
    have hP := hL P (by simp)
    have htail : ∀ Q ∈ L, Q ≠ 0 := fun Q hQ => hL Q (by simp [hQ])
    have hprod : L.prod ≠ 0 := List.prod_ne_zero (fun h => htail 0 h rfl)
    simp only [List.prod_cons, planeDegree_mul hP hprod, List.map_cons, List.sum_cons,
      ih htail]

theorem planeFactors_degree_sum {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    ((planeFactors P).map totalDegree).sum ≤ planeDegree P := by
  calc
    _ ≤ ((planeFactors P).map planeDegree).sum :=
      List.sum_le_sum (fun Q _ => totalDegree_le_planeDegree Q)
    _ = planeDegree (planeFactors P).prod :=
      (planeDegree_list_prod _ (fun Q hQ => (planeFactors_irreducible hQ).ne_zero)).symm
    _ = planeDegree P := planeDegree_associated (planeFactors_prod_associated hP)

theorem irreducible_plane_totalDegree_pos {P : MvPolynomial (Fin 2) K}
    (hP : Irreducible P) : 0 < P.totalDegree := by
  by_contra h
  have hd : P.totalDegree = 0 := by omega
  have heq := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : P.coeff 0 ≠ 0 := by
    intro hc
    exact hP.ne_zero (by simpa [hc] using heq)
  apply hP.not_isUnit
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem collision_factor_degree_ge_two {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree)
    {P : MvPolynomial (Fin 2) K} (hP : P ∈ planeFactors (planeCollision F G)) :
    2 ≤ P.totalDegree := by
  have hpos := irreducible_plane_totalDegree_pos (planeFactors_irreducible hP)
  have hone : P.totalDegree ≠ 1 := fun h =>
    planeCollision_no_degree_one_factor hG hdeg h (planeFactors_dvd hP)
  omega

theorem collision_factor_degree_sum {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree) :
    ((planeFactors (planeCollision F G)).map totalDegree).sum ≤ 2 * F.natDegree :=
  (planeFactors_degree_sum (planeCollision_ne_zero hG hdeg)).trans
    (planeCollision_planeDegree_le F G hdeg.le)

theorem collision_factor_count {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree) :
    (planeFactors (planeCollision F G)).length ≤ F.natDegree := by
  have hsum := collision_factor_degree_sum hG hdeg
  have hlow := List.sum_le_sum (l := planeFactors (planeCollision F G))
    (f := fun _ => 2) (g := totalDegree)
    (fun P hP => collision_factor_degree_ge_two hG hdeg hP)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hlow
  omega

theorem collision_factor_degree_le {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree)
    {P : MvPolynomial (Fin 2) K} (hP : P ∈ planeFactors (planeCollision F G)) :
    P.totalDegree ≤ 2 * F.natDegree := by
  apply le_trans _ (collision_factor_degree_sum hG hdeg)
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨P, hP, rfl⟩)

theorem planeFactors_zero_cover {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (v : Fin 2 → K) (hv : eval v P = 0) :
    ∃ Q ∈ planeFactors P, eval v Q = 0 := by
  obtain ⟨u, hu⟩ := planeFactors_prod_associated hP
  have hz : eval v ((planeFactors P).prod) = 0 := by
    have hm := congrArg (eval v) hu
    rw [map_mul, hv] at hm
    exact (mul_eq_zero.mp hm).resolve_right
      ((u.isUnit.map (eval v)).ne_zero)
  rw [map_list_prod, List.prod_eq_zero_iff] at hz
  obtain ⟨Q, hQ, hzero⟩ := List.mem_map.mp hz
  exact ⟨Q, hQ, hzero⟩

end
end Erdos421
