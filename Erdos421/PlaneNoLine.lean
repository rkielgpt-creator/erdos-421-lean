module

public import Erdos421.PlaneDegree
public import Erdos421.NoLine
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring


@[expose] public section

namespace Erdos421
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

theorem plane_exponent_le_one {s : Fin 2 →₀ ℕ}
    (hs : (s.sum fun _ e => e) ≤ 1) :
    s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
  rw [plane_exponent_sum] at hs
  have h : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨
      (s 0 = 0 ∧ s 1 = 1) := by omega
  rcases h with h | h | h
  · left
    ext i
    fin_cases i <;> simp [h.1, h.2]
  · right; left
    ext i
    fin_cases i <;> simp [h.1, h.2]
  · right; right
    ext i
    fin_cases i <;> simp [h.1, h.2]

def planeAffine (a b c : K) : MvPolynomial (Fin 2) K :=
  C c + C a * X 0 + C b * X 1

theorem plane_eq_affine_of_totalDegree_le_one {P : MvPolynomial (Fin 2) K}
    (hP : P.totalDegree ≤ 1) :
    P = planeAffine (P.coeff (Finsupp.single 0 1))
      (P.coeff (Finsupp.single 1 1)) (P.coeff 0) := by
  ext s
  by_cases hs : s = 0
  · subst s
    simp [planeAffine, MvPolynomial.coeff_X, eq_comm (a := (0 : Fin 2 →₀ ℕ)), Finsupp.single_eq_zero]
  by_cases h0 : s = Finsupp.single 0 1
  · subst s
    simp [planeAffine, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, Ne.symm hs]
  by_cases h1 : s = Finsupp.single 1 1
  · subst s
    simp [planeAffine, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, Ne.symm hs]
  have hz : P.coeff s = 0 := by
    by_contra hcoeff
    have hexp := le_totalDegree (mem_support_iff.mpr hcoeff)
    have := plane_exponent_le_one (hexp.trans hP)
    exact this.elim hs (fun hh => hh.elim h0 h1)
  simp [planeAffine, MvPolynomial.coeff_X, hz, hs, h0, h1]

def planeSubstitution (a b c d : K) :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![affine a b, affine c d]

theorem planeSubstitution_collision (F G : Polynomial K) (a b c d : K) :
    planeSubstitution a b c d (planeCollision F G) =
      F.comp (affine a b) - G.comp (affine c d) := by
  simp [planeSubstitution, planeCollision, ← Polynomial.comp_eq_aeval]

theorem planeSubstitution_affine (a b c u v w z : K) :
    planeSubstitution u v w z (planeAffine a b c) =
      affine (a * u + b * w) (a * v + b * z + c) := by
  simp [planeSubstitution, planeAffine, affine]
  ring

theorem planeCollision_ne_zero {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree) :
    planeCollision F G ≠ 0 := by
  intro h
  have hz := congrArg (planeSubstitution (1 : K) 0 0 0) h
  rw [planeSubstitution_collision, map_zero] at hz
  exact no_affine_line hG hdeg 1 0 0 0 (Or.inl one_ne_zero) hz

theorem planeCollision_no_affine_factor {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree)
    (a b c : K) (hdir : a ≠ 0 ∨ b ≠ 0) :
    ¬ planeAffine a b c ∣ planeCollision F G := by
  intro hdvd
  by_cases hb : b = 0
  · have ha := hdir.resolve_right (by simp [hb])
    let φ := planeSubstitution 0 (-c / a) 1 0
    have hz : φ (planeAffine a b c) = 0 := by
      dsimp [φ]
      rw [planeSubstitution_affine, hb]
      have heq : a * (-c / a) + (0 : K) * 0 + c = 0 := by field_simp; ring
      rw [show a * 0 + (0 : K) * 1 = 0 by ring, heq]
      simp [affine]
    have hm := φ.toRingHom.map_dvd hdvd
    change φ (planeAffine a b c) ∣ φ (planeCollision F G) at hm
    rw [hz, zero_dvd_iff, planeSubstitution_collision] at hm
    exact no_affine_line hG hdeg 0 (-c / a) 1 0 (Or.inr one_ne_zero) hm
  · let φ := planeSubstitution 1 0 (-a / b) (-c / b)
    have hz : φ (planeAffine a b c) = 0 := by
      dsimp [φ]
      rw [planeSubstitution_affine]
      have h1 : a * 1 + b * (-a / b) = 0 := by field_simp; ring
      have h2 : a * 0 + b * (-c / b) + c = 0 := by field_simp; ring
      rw [h1, h2]
      simp [affine]
    have hm := φ.toRingHom.map_dvd hdvd
    change φ (planeAffine a b c) ∣ φ (planeCollision F G) at hm
    rw [hz, zero_dvd_iff, planeSubstitution_collision] at hm
    exact no_affine_line hG hdeg 1 0 (-a / b) (-c / b) (Or.inl one_ne_zero) hm

theorem planeCollision_no_degree_one_factor {F G : Polynomial K}
    (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree)
    {P : MvPolynomial (Fin 2) K} (hP : P.totalDegree = 1) :
    ¬ P ∣ planeCollision F G := by
  have heq := plane_eq_affine_of_totalDegree_le_one hP.le
  have hdir : P.coeff (Finsupp.single 0 1) ≠ 0 ∨
      P.coeff (Finsupp.single 1 1) ≠ 0 := by
    by_contra h
    push_neg at h
    have hc : P = C (P.coeff 0) := by simpa [planeAffine, h.1, h.2] using heq
    have hd := congrArg totalDegree hc
    simp [hP] at hd
  rw [heq]
  exact planeCollision_no_affine_factor hG hdeg _ _ _ hdir

end
end Erdos421
