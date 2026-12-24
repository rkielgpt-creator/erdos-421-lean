module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.FinCases


@[expose] public section

/-! Degree accounting for the irreducible factors of a plane collision curve.
The sum of the two coordinate degrees is additive on nonzero products.  This
provides a factor budget without assuming total-degree multiplicativity. -/

namespace Erdos421
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

def planeDegree (P : MvPolynomial (Fin 2) K) : ℕ :=
  P.degreeOf 0 + P.degreeOf 1

theorem plane_exponent_sum (s : Fin 2 →₀ ℕ) :
    (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype]
  · exact Fin.sum_univ_two _
  · intro i
    rfl

theorem totalDegree_le_planeDegree (P : MvPolynomial (Fin 2) K) :
    P.totalDegree ≤ planeDegree P := by
  apply Finset.sup_le
  intro s hs
  rw [plane_exponent_sum]
  exact Nat.add_le_add
    ((degreeOf_le_iff.mp le_rfl) s hs : s 0 ≤ P.degreeOf 0)
    ((degreeOf_le_iff.mp le_rfl) s hs : s 1 ≤ P.degreeOf 1)

theorem planeDegree_le_twice_totalDegree (P : MvPolynomial (Fin 2) K) :
    planeDegree P ≤ 2 * P.totalDegree := by
  have h0 := degreeOf_le_totalDegree P 0
  have h1 := degreeOf_le_totalDegree P 1
  dsimp [planeDegree]
  omega

theorem plane_degreeOf_zero_mul {P Q : MvPolynomial (Fin 2) K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).degreeOf 0 = P.degreeOf 0 + Q.degreeOf 0 := by
  simp only [← natDegree_finSuccEquiv, map_mul]
  apply Polynomial.natDegree_mul
  · intro h
    exact hP ((finSuccEquiv K 1).injective (by simpa using h))
  · intro h
    exact hQ ((finSuccEquiv K 1).injective (by simpa using h))

theorem plane_degreeOf_one_mul {P Q : MvPolynomial (Fin 2) K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).degreeOf 1 = P.degreeOf 1 + Q.degreeOf 1 := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he : e 1 = 0 := by simp [e]
  have hd (R : MvPolynomial (Fin 2) K) :
      (rename e R).degreeOf 0 = R.degreeOf 1 := by
    simpa only [he] using degreeOf_rename_of_injective e.injective (p := R) 1
  have hi := rename_injective (R := K) e e.injective
  have hP' : rename e P ≠ 0 := by
    intro h
    apply hP
    exact hi (by simpa using h)
  have hQ' : rename e Q ≠ 0 := by
    intro h
    apply hQ
    exact hi (by simpa using h)
  have h := plane_degreeOf_zero_mul hP' hQ'
  rw [← map_mul, hd, hd, hd] at h
  exact h

theorem planeDegree_mul {P Q : MvPolynomial (Fin 2) K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    planeDegree (P * Q) = planeDegree P + planeDegree Q := by
  simp only [planeDegree, plane_degreeOf_zero_mul hP hQ, plane_degreeOf_one_mul hP hQ]
  omega

theorem plane_degreeOf_zero_isUnit {P : MvPolynomial (Fin 2) K}
    (hP : IsUnit P) : P.degreeOf 0 = 0 := by
  rw [← natDegree_finSuccEquiv]
  exact Polynomial.natDegree_eq_zero_of_isUnit (hP.map (finSuccEquiv K 1))

theorem planeDegree_isUnit {P : MvPolynomial (Fin 2) K}
    (hP : IsUnit P) : planeDegree P = 0 := by
  have h0 := plane_degreeOf_zero_isUnit hP
  have h1 := plane_degreeOf_zero_isUnit (hP.map (rename (Equiv.swap (0 : Fin 2) 1)))
  have he := degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective
    (p := P) 1
  simp only [Equiv.swap_apply_right] at he
  rw [he] at h1
  simp [planeDegree, h0, h1]

theorem planeDegree_associated {P Q : MvPolynomial (Fin 2) K}
    (h : Associated P Q) : planeDegree P = planeDegree Q := by
  obtain ⟨u, rfl⟩ := h
  by_cases hP : P = 0
  · simp [hP, planeDegree]
  · rw [planeDegree_mul hP u.ne_zero, planeDegree_isUnit u.isUnit, add_zero]

theorem totalDegree_toMvPolynomial_le (F : Polynomial K) (i : Fin 2) :
    (F.toMvPolynomial i).totalDegree ≤ F.natDegree := by
  conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq F]
  simp only [Polynomial.sum, map_sum, map_mul, map_pow,
    Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
  apply totalDegree_finsetSum_le
  intro n hn
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add, totalDegree_X_pow]
  exact Polynomial.le_natDegree_of_mem_supp n hn

def planeCollision (F G : Polynomial K) : MvPolynomial (Fin 2) K :=
  F.toMvPolynomial 0 - G.toMvPolynomial 1

theorem planeCollision_totalDegree_le (F G : Polynomial K)
    (hdeg : G.natDegree ≤ F.natDegree) :
    (planeCollision F G).totalDegree ≤ F.natDegree := by
  apply (totalDegree_sub _ _).trans
  exact max_le (totalDegree_toMvPolynomial_le F 0)
    ((totalDegree_toMvPolynomial_le G 1).trans hdeg)

theorem planeCollision_planeDegree_le (F G : Polynomial K)
    (hdeg : G.natDegree ≤ F.natDegree) :
    planeDegree (planeCollision F G) ≤ 2 * F.natDegree :=
  (planeDegree_le_twice_totalDegree _).trans
    (Nat.mul_le_mul_left 2 (planeCollision_totalDegree_le F G hdeg))

end
end Erdos421
