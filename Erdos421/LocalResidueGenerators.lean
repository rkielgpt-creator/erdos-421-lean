module

public import Erdos421.PlaneMultiplicityDeterminants


@[expose] public section

/-! Explicit common generators modulo a prime power for all polynomial
functions on one residue class. Their number per weight is controlled by the
actual multiplicity, and the coordinate choice is proved to exist. -/

namespace Erdos421
noncomputable section
open Polynomial Finset

theorem integer_vertical_order_expansion {ι : Type*}
    (F G : Polynomial (Polynomial ℤ)) (p : ℕ) (hp : p.Prime)
    (x y : ι → ℤ) (hx : ∀ i, (p : ℤ) ∣ x i) (hy : ∀ i, (p : ℤ) ∣ y i)
    (μ : ℕ) (hlow : ∀ j < μ, (p : ℤ) ∣ (F.coeff j).coeff 0)
    (hunit : ¬(p : ℤ) ∣ (F.coeff μ).coeff 0) (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) : ∃ c : Fin μ × Fin E → ZMod (p ^ E), ∀ i,
      ∑ uv, c uv * (((x i : ℤ) : ZMod (p ^ E)) ^ uv.2.val *
        ((y i : ℤ) : ZMod (p ^ E)) ^ uv.1.val) =
          ((G.evalEval (x i) (y i) : ℤ) : ZMod (p ^ E)) := by
  let f : ℤ →+* ZMod (p ^ E) := Int.castRingHom _
  let g := mapRingHom f
  let x' : ι → ZMod (p ^ E) := fun i => f (x i)
  let y' : ι → ZMod (p ^ E) := fun i => f (y i)
  have hpzero : (f p) ^ E = 0 := by
    rw [map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hxE : x' ^ E = 0 := by
    ext i
    have h := pow_dvd_pow_of_dvd (f.map_dvd (hx i)) E
    change (f (p : ℤ)) ^ E ∣ (f (x i)) ^ E at h
    rwa [hpzero, zero_dvd_iff] at h
  have hyE : y' ^ E = 0 := by
    ext i
    have h := pow_dvd_pow_of_dvd (f.map_dvd (hy i)) E
    change (f (p : ℤ)) ^ E ∣ (f (y i)) ^ E at h
    rwa [hpzero, zero_dvd_iff] at h
  have hlow' (j : ℕ) (hj : j < μ) : f p ∣ ((F.map g).coeff j).coeff 0 := by
    rw [show ((F.map g).coeff j).coeff 0 = f ((F.coeff j).coeff 0) by simp [g, coeff_map]]
    exact f.map_dvd (hlow j hj)
  have hunit' : IsUnit (((F.map g).coeff μ).coeff 0) := by
    rw [show ((F.map g).coeff μ).coeff 0 = f ((F.coeff μ).coeff 0) by simp [g, coeff_map]]
    change IsUnit (((F.coeff μ).coeff 0 : ℤ) : ZMod (p^E))
    exact integer_unit_mod_prime_power p hp ((F.coeff μ).coeff 0) hunit E
  have hroot' : aevalTower (aeval x') y' (F.map g) = 0 := by
    ext i
    rw [bivariate_aeval_pi_apply, map_mapRingHom_evalEval, hroot i, map_zero]
    rfl
  obtain ⟨c, hc⟩ := nilpotent_bivariate_expansion (F.map g) (G.map g) (f p) ⟨E, hpzero⟩
    x' y' E μ hxE ⟨E, hyE⟩ hlow' hunit' hroot'
  refine ⟨c, fun i => ?_⟩
  have h := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul,
    bivariate_aeval_pi_apply, map_mapRingHom_evalEval] at h
  change (∑ uv, c uv * ((f (x i)) ^ uv.2.val * (f (y i)) ^ uv.1.val)) = f (G.evalEval (x i) (y i))
  simpa only [x', y', g, map_mapRingHom_evalEval] using h

theorem plane_local_multiplicity_generators {ι : Type*}
    (F : MvPolynomial (Fin 2) ℤ) (p : ℕ) (hp : p.Prime) (hdegree : F.totalDegree < p)
    (a : Fin 2 → ℤ) (x : ι → Fin 2 → ℤ) (hred : planeResiduePolynomial p F a ≠ 0)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j) (hroot : ∀ i, MvPolynomial.eval (x i) F = 0)
    (E : ℕ) : ∃ t : ℤ, ∀ G : MvPolynomial (Fin 2) ℤ,
      ∃ c : Fin (planeResidueMultiplicity p F a) × Fin E → ZMod (p ^ E), ∀ i,
      ∑ uv, c uv *
        (((planeResidueCoordinates a t (x i) 0 : ℤ) : ZMod (p ^ E)) ^ uv.2.val *
         ((planeResidueCoordinates a t (x i) 1 : ℤ) : ZMod (p ^ E)) ^ uv.1.val) =
        ((MvPolynomial.eval (x i) G : ℤ) : ZMod (p ^ E)) := by
  obtain ⟨t, hlow, hunit⟩ := exists_plane_residue_preparation F p hp hdegree a hred
  refine ⟨t, fun G => ?_⟩
  let H := planeResiduePrepared a t F
  let y : ι → Fin 2 → ℤ := fun i => planeResidueCoordinates a t (x i)
  have hy (i : ι) (j : Fin 2) : (p : ℤ) ∣ y i j :=
    planeResidueCoordinates_dvd a (x i) p t (hx i) j
  obtain ⟨c, hc⟩ := integer_vertical_order_expansion (planeAsBivariate H)
    (planeAsBivariate (planeResiduePrepared a t G)) p hp
    (fun i => y i 0) (fun i => y i 1) (fun i => hy i 0) (fun i => hy i 1)
    (planeResidueMultiplicity p F a) hlow hunit
    (fun i => by rw [planeAsBivariate_eval, planeResiduePrepared_eval, hroot i]) E
  refine ⟨c, fun i => ?_⟩
  simpa only [y, planeAsBivariate_eval, planeResiduePrepared_eval] using hc i

end
end Erdos421
