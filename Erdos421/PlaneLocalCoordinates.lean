module

public import Erdos421.PlaneLocalOrder


@[expose] public section

/-! Integral translations and shears for preparing residue points. These
changes preserve evaluations and congruences and commute with reduction. -/

namespace Erdos421
noncomputable section
open MvPolynomial

def planeTranslation {R : Type*} [CommRing R] (a : Fin 2 → R) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C (fun i => X i + C (a i))

def planeRingShear {R : Type*} [CommRing R] (t : R) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C (fun i => if i = 0 then X 0 + C t * X 1 else X 1)

theorem planeTranslation_eval {R : Type*} [CommRing R] (a z : Fin 2 → R)
    (F : MvPolynomial (Fin 2) R) :
    eval z (planeTranslation a F) = eval (fun i => z i + a i) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeTranslation]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    simp [planeTranslation]

theorem planeTranslation_constant {R : Type*} [CommRing R]
    (a : Fin 2 → R) (F : MvPolynomial (Fin 2) R) :
    (planeTranslation a F).coeff 0 = eval a F := by
  have h := planeTranslation_eval a (fun _ => 0) F
  simpa only [zero_add, eval_zero', constantCoeff_eq] using h

theorem planeTranslation_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin 2 → R) (F : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (planeTranslation a F) =
      planeTranslation (fun i => f (a i)) (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeTranslation]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF => simp only [map_mul, hF]; simp [planeTranslation]

theorem planeTranslation_degree_le {K : Type*} [Field K]
    (a : Fin 2 → K) (F : MvPolynomial (Fin 2) K) :
    (planeTranslation a F).totalDegree ≤ F.totalDegree := by
  apply plane_linear_substitution_degree_le
  intro i
  exact (totalDegree_add _ _).trans (by simp)

theorem planeRingShear_eval {R : Type*} [CommRing R]
    (t : R) (F : MvPolynomial (Fin 2) R) (z : Fin 2 → R) :
    eval z (planeRingShear t F) = eval ![z 0 + t * z 1, z 1] F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeRingShear]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    fin_cases i <;> simp [planeRingShear]

theorem planeRingShear_map {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (t : R) (F : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (planeRingShear t F) = planeShear (f t) (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeRingShear, planeShear]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    fin_cases i <;> simp [planeRingShear, planeShear]

def planeResiduePrepared {R : Type*} [CommRing R]
    (a : Fin 2 → R) (t : R) (F : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  planeRingShear t (planeTranslation a F)

def planeResidueCoordinates {R : Type*} [CommRing R]
    (a : Fin 2 → R) (t : R) (z : Fin 2 → R) : Fin 2 → R :=
  ![z 0 - a 0 - t * (z 1 - a 1), z 1 - a 1]

theorem planeResiduePrepared_eval {R : Type*} [CommRing R]
    (a : Fin 2 → R) (t : R) (F : MvPolynomial (Fin 2) R) (z : Fin 2 → R) :
    eval (planeResidueCoordinates a t z) (planeResiduePrepared a t F) = eval z F := by
  rw [planeResiduePrepared, planeRingShear_eval, planeTranslation_eval]
  apply congrArg (fun v : Fin 2 → R => eval v F)
  funext i
  fin_cases i <;> simp [planeResidueCoordinates]

theorem planeResidueCoordinates_dvd {R : Type*} [CommRing R]
    (a z : Fin 2 → R) (p t : R) (h : ∀ i, p ∣ z i - a i) :
    ∀ i, p ∣ planeResidueCoordinates a t z i := by
  intro i
  fin_cases i
  · exact dvd_sub (h 0) (dvd_mul_of_dvd_right (h 1) t)
  · exact h 1

end
end Erdos421
