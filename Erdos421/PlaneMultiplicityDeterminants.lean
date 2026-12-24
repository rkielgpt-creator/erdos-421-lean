module

public import Erdos421.PlaneLocalCoordinates
public import Erdos421.LocalOrderDeterminants


@[expose] public section

/-! Local determinant divisibility with the actual multiplicity of the
reduced plane equation at a residue point, for primes larger than its degree.
The local division and direction choice are proved, not additional hypotheses. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

def planeResiduePolynomial (p : ℕ) (F : MvPolynomial (Fin 2) ℤ) (a : Fin 2 → ℤ) :
    MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) (planeTranslation a F)

def planeResidueMultiplicity (p : ℕ) (F : MvPolynomial (Fin 2) ℤ) (a : Fin 2 → ℤ) : ℕ :=
  planeOrder (planeResiduePolynomial p F a)

theorem planeResidueMultiplicity_pos (p : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (a : Fin 2 → ℤ) (hred : planeResiduePolynomial p F a ≠ 0)
    (ha : (p : ℤ) ∣ eval a F) : 0 < planeResidueMultiplicity p F a := by
  apply planeOrder_pos_of_constant_zero _ hred
  rw [planeResiduePolynomial, coeff_map, planeTranslation_constant]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha

theorem plane_map_degree_le {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : MvPolynomial (Fin 2) R) :
    (MvPolynomial.map f F).totalDegree ≤ F.totalDegree := by
  exact Finset.sup_mono (support_map_subset f F)

theorem planeResidueMultiplicity_le_degree (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ) (a : Fin 2 → ℤ) :
    planeResidueMultiplicity p F a ≤ F.totalDegree := by
  apply (planeOrder_le_totalDegree _).trans
  rw [planeResiduePolynomial, planeTranslation_map]
  exact (planeTranslation_degree_le _ _).trans (plane_map_degree_le _ _)

theorem plane_residue_prepared_coeff (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ) (a : Fin 2 → ℤ) (t : ℤ) (j : ℕ) :
    (rayPolynomial (t : ZMod p) (planeResiduePolynomial p F a)).coeff j =
      (((planeAsBivariate (planeResiduePrepared a t F)).coeff j).coeff 0 : ZMod p) := by
  let f : ℤ →+* ZMod p := Int.castRingHom _
  have hmap : MvPolynomial.map f (planeResiduePrepared a t F) =
      planeShear (t : ZMod p) (planeResiduePolynomial p F a) := by
    rw [planeResiduePrepared, planeRingShear_map]
    rfl
  rw [rayPolynomial_eq_shear_specialization, ← hmap, planeAsBivariate_map]
  simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem exists_plane_residue_preparation
    (F : MvPolynomial (Fin 2) ℤ) (p : ℕ) (hp : p.Prime) (hdegree : F.totalDegree < p)
    (a : Fin 2 → ℤ) (hred : planeResiduePolynomial p F a ≠ 0) :
    ∃ t : ℤ,
      (∀ j < planeResidueMultiplicity p F a,
        (p : ℤ) ∣ ((planeAsBivariate (planeResiduePrepared a t F)).coeff j).coeff 0) ∧
      ¬(p : ℤ) ∣ ((planeAsBivariate (planeResiduePrepared a t F)).coeff
        (planeResidueMultiplicity p F a)).coeff 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := planeResiduePolynomial p F a
  let μ := planeResidueMultiplicity p F a
  have hμp : μ < p := (planeResidueMultiplicity_le_degree p F a).trans_lt hdegree
  have hcard : (planeOrder P : Cardinal) < Cardinal.mk (ZMod p) := by
    simpa only [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt, P, μ, planeResidueMultiplicity] using hμp
  obtain ⟨t₀, ht₀, htlow⟩ := exists_local_order_direction_of_card P hred hcard
  let t : ℤ := t₀.val
  have ht : (t : ZMod p) = t₀ := by
    dsimp [t]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let H := planeResiduePrepared a t F
  have hlow (j : ℕ) (hj : j < μ) : (p : ℤ) ∣ ((planeAsBivariate H).coeff j).coeff 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← plane_residue_prepared_coeff p F a t j, ht]
    exact htlow j hj
  have hunit : ¬(p : ℤ) ∣ ((planeAsBivariate H).coeff μ).coeff 0 := by
    intro h
    apply ht₀
    rw [← ht, plane_residue_prepared_coeff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  exact ⟨t, hlow, hunit⟩

theorem plane_local_determinant_at_multiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (p : ℕ) (hp : p.Prime) (hdegree : F.totalDegree < p)
    (a : Fin 2 → ℤ) (x : ι → Fin 2 → ℤ)
    (hred : planeResiduePolynomial p F a ≠ 0) (ha : (p : ℤ) ∣ eval a F)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j) (hroot : ∀ i, eval (x i) F = 0)
    (E : ℕ) (hE : 2 * planeResidueMultiplicity p F a * E +
      3 * planeResidueMultiplicity p F a * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => eval (x i) (G j)) := by
  let μ := planeResidueMultiplicity p F a
  have hμ : 0 < μ := planeResidueMultiplicity_pos p F a hred ha
  obtain ⟨t, hlow, hunit⟩ := exists_plane_residue_preparation F p hp hdegree a hred
  let H := planeResiduePrepared a t F
  let y : ι → Fin 2 → ℤ := fun i => planeResidueCoordinates a t (x i)
  have hy (i : ι) (j : Fin 2) : (p : ℤ) ∣ y i j :=
    planeResidueCoordinates_dvd a (x i) p t (hx i) j
  have h := integer_vertical_order_determinant (planeAsBivariate H)
    (fun j => planeAsBivariate (planeResiduePrepared a t (G j))) p hp
    (fun i => y i 0) (fun i => y i 1) (fun i => hy i 0) (fun i => hy i 1)
    μ hμ hlow hunit
    (fun i => by rw [planeAsBivariate_eval, planeResiduePrepared_eval, hroot i]) E hE
  simpa only [y, planeAsBivariate_eval, planeResiduePrepared_eval] using h

end
end Erdos421
