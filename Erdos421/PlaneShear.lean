module

public import Erdos421.PlanePolynomialEquivalence


@[expose] public section

/-! Invertible linear coordinate changes on the affine plane and preservation
of total-degree upper bounds. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset

variable {K : Type*} [Field K]

def planeShear (t : K) : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  eval₂Hom C (fun i => if i = 0 then X 0 + C t * X 1 else X 1)

theorem plane_linear_substitution_degree_le (v : Fin 2 → MvPolynomial (Fin 2) K)
    (hv : ∀ i, (v i).totalDegree ≤ 1) (F : MvPolynomial (Fin 2) K) :
    (eval₂Hom C v F).totalDegree ≤ F.totalDegree := by
  have hsum : eval₂Hom C v F = ∑ s ∈ F.support, eval₂Hom C v (monomial s (F.coeff s)) := by
    conv_lhs => rw [as_sum F]
    simp only [map_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂Hom_monomial, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_two]
    have hpow (i : Fin 2) : (v i ^ s i).totalDegree ≤ s i :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hv i))
    have h := (totalDegree_mul (C (F.coeff s)) (v 0 ^ s 0 * v 1 ^ s 1)).trans
      (Nat.add_le_add_left ((totalDegree_mul _ _).trans (Nat.add_le_add (hpow 0) (hpow 1))) _)
    simp only [totalDegree_C, zero_add] at h
    apply h.trans
    rw [← plane_exponent_sum]
    exact le_totalDegree hs
  · intro i
    exact pow_zero _

theorem planeShear_degree_le (t : K) (F : MvPolynomial (Fin 2) K) :
    (planeShear t F).totalDegree ≤ F.totalDegree := by
  apply plane_linear_substitution_degree_le
  intro i
  split_ifs
  · apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem planeShear_comp (t u : K) (F : MvPolynomial (Fin 2) K) :
    planeShear t (planeShear u F) = planeShear (t + u) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeShear]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    fin_cases i
    · simp [planeShear]
      ring
    · simp [planeShear]

theorem planeShear_zero (F : MvPolynomial (Fin 2) K) : planeShear 0 F = F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeShear]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    fin_cases i <;> simp [planeShear]

def planeShearEquiv (t : K) : MvPolynomial (Fin 2) K ≃+* MvPolynomial (Fin 2) K :=
  { planeShear t with
    invFun := planeShear (-t)
    left_inv := fun F => by
      change planeShear (-t) (planeShear t F) = F
      rw [planeShear_comp, neg_add_cancel, planeShear_zero]
    right_inv := fun F => by
      change planeShear t (planeShear (-t) F) = F
      rw [planeShear_comp, add_neg_cancel, planeShear_zero] }

theorem planeShear_totalDegree (t : K) (F : MvPolynomial (Fin 2) K) :
    (planeShear t F).totalDegree = F.totalDegree := by
  apply le_antisymm (planeShear_degree_le t F)
  have h := planeShear_degree_le (-t) (planeShear t F)
  simpa only [planeShear_comp, neg_add_cancel, planeShear_zero] using h

theorem planeShear_eval (t : K) (F : MvPolynomial (Fin 2) K) (x : Fin 2 → K) :
    eval x (planeShear t F) = eval ![x 0 + t * x 1, x 1] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeShear]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    fin_cases i <;> simp [planeShear]

end
end Erdos421
