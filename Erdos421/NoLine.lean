module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.Linarith


@[expose] public section

/-!
The no-affine-line argument, expressed by arbitrary nonconstant affine
parameterizations. All coefficient fields are allowed, including ℂ and ℚ.
-/

namespace Erdos421
open Polynomial

noncomputable section
variable {K : Type*} [Field K]

def affine (a b : K) : K[X] := C a * X + C b

theorem affine_natDegree_le (a b : K) : (affine a b).natDegree ≤ 1 := by
  unfold affine
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_le_of_degree_le (degree_C_mul_X_le a)) (by simp))

theorem affine_natDegree (a b : K) (ha : a ≠ 0) : (affine a b).natDegree = 1 := by
  unfold affine
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp [ha]
  · simp [ha]

/-- Every nonvertical affine substitution leaves a nonzero polynomial. -/
theorem no_nonvertical_line {F G : K[X]} (hdeg : G.natDegree < F.natDegree)
    (a b c d : K) (ha : a ≠ 0) :
    F.comp (affine a b) - G.comp (affine c d) ≠ 0 := by
  have hF : (F.comp (affine a b)).natDegree = F.natDegree := by
    rw [natDegree_comp, affine_natDegree a b ha, mul_one]
  have hG : (G.comp (affine c d)).natDegree ≤ G.natDegree := by
    calc
      _ = G.natDegree * (affine c d).natDegree := natDegree_comp
      _ ≤ G.natDegree * 1 := Nat.mul_le_mul_left _ (affine_natDegree_le c d)
      _ = G.natDegree := Nat.mul_one _
  intro hz
  have heq := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
  omega

/-- Every vertical affine substitution leaves a nonzero polynomial. -/
theorem no_vertical_line {F G : K[X]} (hG : 0 < G.natDegree)
    (b c d : K) (hc : c ≠ 0) :
    F.comp (affine 0 b) - G.comp (affine c d) ≠ 0 := by
  have hleft : (F.comp (affine 0 b)).natDegree = 0 := by
    simp [affine, comp_C]
  have hright : (G.comp (affine c d)).natDegree = G.natDegree := by
    rw [natDegree_comp, affine_natDegree c d hc, mul_one]
  intro hz
  have heq := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
  omega

/-- Manuscript: no affine line, in its full parametric form. -/
theorem no_affine_line {F G : K[X]} (hG : 0 < G.natDegree)
    (hdeg : G.natDegree < F.natDegree) (a b c d : K)
    (hdirection : a ≠ 0 ∨ c ≠ 0) :
    F.comp (affine a b) - G.comp (affine c d) ≠ 0 := by
  by_cases ha : a = 0
  · subst a
    exact no_vertical_line hG b c d (hdirection.resolve_left (by simp))
  · exact no_nonvertical_line hdeg a b c d ha

end

noncomputable section
variable {K : Type*} [CommRing K] [IsDomain K]

def linearProduct : List K → K[X]
  | [] => 1
  | r :: rs => (X + C r) * linearProduct rs

theorem linearProduct_ne_zero (rs : List K) : linearProduct rs ≠ 0 := by
  induction rs with
  | nil => simp [linearProduct]
  | cons r rs ih => exact mul_ne_zero (X_add_C_ne_zero r) ih

theorem linearProduct_natDegree (rs : List K) : (linearProduct rs).natDegree = rs.length := by
  induction rs with
  | nil => simp [linearProduct]
  | cons r rs ih =>
    rw [linearProduct, natDegree_mul (X_add_C_ne_zero r) (linearProduct_ne_zero rs),
      natDegree_X_add_C, ih]
    simp [Nat.add_comm]

omit [IsDomain K] in
theorem eval_linearProduct (rs : List K) (x : K) :
    (linearProduct rs).eval x = (rs.map (fun r => x + r)).prod := by
  induction rs with
  | nil => simp [linearProduct]
  | cons r rs ih => simp [linearProduct, ih]

def lowerOffsets (k₁ k₂ g : ℕ) : List K :=
  (List.range k₁).map (fun i : ℕ => -(i : K)) ++
  (List.range k₂).map (fun j : ℕ => (g : K) + 1 + (j : K))

def upperOffsets (m : ℕ) : List K := (List.range m).map (fun j : ℕ => (j : K))

end

noncomputable section
variable {K : Type*} [Field K]

/-- Specialization to the exact two-run collision polynomials, uniformly in the gap size. -/
theorem collision_polynomial_no_line (k₁ k₂ m g : ℕ) (hm : 0 < m)
    (hkm : m < k₁ + k₂) (a b c d : K) (hdir : a ≠ 0 ∨ c ≠ 0) :
    (linearProduct (lowerOffsets (K := K) k₁ k₂ g)).comp (affine a b) -
      (linearProduct (upperOffsets (K := K) m)).comp (affine c d) ≠ 0 := by
  apply no_affine_line _ _ a b c d hdir
  · simpa [linearProduct_natDegree, upperOffsets] using hm
  · simpa [linearProduct_natDegree, lowerOffsets, upperOffsets] using hkm

end
end Erdos421
