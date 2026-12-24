module

public import Erdos421.ResidueFamilyDeterminants


@[expose] public section

/-! The sum of multiplicities over the whole affine residue plane, and its
determinant consequence for any integer point set with nonzero reduction. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

theorem planeTranslation_comp {R : Type*} [CommRing R]
    (a b : Fin 2 → R) (F : MvPolynomial (Fin 2) R) :
    planeTranslation a (planeTranslation b F) = planeTranslation (a + b) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeTranslation]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, hF]
    congr 1
    simp [planeTranslation, add_assoc]

theorem planeTranslation_zero {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) : planeTranslation 0 F = F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeTranslation]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF => simp only [map_mul, hF]; simp [planeTranslation]

theorem planeTranslation_ne_zero {R : Type*} [CommRing R]
    (a : Fin 2 → R) (F : MvPolynomial (Fin 2) R) (hF : F ≠ 0) :
    planeTranslation a F ≠ 0 := by
  intro h
  have h' := congrArg (planeTranslation (-a)) h
  rw [planeTranslation_comp, neg_add_cancel, planeTranslation_zero, map_zero] at h'
  exact hF h'

theorem planeResiduePolynomial_ne_zero (p : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hF : MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0) (a : Fin 2 → ℤ) :
    planeResiduePolynomial p F a ≠ 0 := by
  rw [planeResiduePolynomial, planeTranslation_map]
  exact planeTranslation_ne_zero _ _ hF

def residueLift (p : ℕ) (a : Fin 2 → ZMod p) : Fin 2 → ℤ := fun j => (a j).val

theorem residueLift_cast (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) (j : Fin 2) :
    (residueLift p a j : ZMod p) = a j := by
  simp only [residueLift, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem residueLift_dvd_sub (p : ℕ) [NeZero p] (z : Fin 2 → ℤ) (j : Fin 2) :
    (p : ℤ) ∣ z j - residueLift p (fun i => (z i : ZMod p)) j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [Int.cast_sub, residueLift_cast, sub_self]

theorem plane_eval_cast_congr (p : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (x y : Fin 2 → ℤ) (hxy : ∀ j, (p : ℤ) ∣ x j - y j) :
    (Int.castRingHom (ZMod p)) (eval x F) = (Int.castRingHom (ZMod p)) (eval y F) := by
  let f := Int.castRingHom (ZMod p)
  have h : f ∘ x = f ∘ y := by
    funext j
    apply sub_eq_zero.mp
    rw [Function.comp_apply, Function.comp_apply, ← map_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hxy j)
  rw [eval₂_comp, eval₂_comp, h]

def weightedResidueCount (p : ℕ) [Fact p.Prime] (F : MvPolynomial (Fin 2) ℤ) : ℕ :=
  ∑ a : Fin 2 → ZMod p, planeResidueMultiplicity p F (residueLift p a)

theorem weightedResidueCount_pos_of_point (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ) (hF : MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0)
    (z : Fin 2 → ℤ) (hz : eval z F = 0) : 0 < weightedResidueCount p F := by
  let a : Fin 2 → ZMod p := fun j => z j
  have hbase : (p : ℤ) ∣ eval (residueLift p a) F := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have h := plane_eval_cast_congr p F z (residueLift p a) (residueLift_dvd_sub p z)
    rw [hz, map_zero] at h
    exact h.symm
  have hpos := planeResidueMultiplicity_pos p F (residueLift p a)
    (planeResiduePolynomial_ne_zero p F hF _) hbase
  apply hpos.trans_le
  unfold weightedResidueCount
  exact single_le_sum (f := fun b : Fin 2 → ZMod p =>
    planeResidueMultiplicity p F (residueLift p b)) (fun _ _ => Nat.zero_le _) (mem_univ a)

theorem plane_determinant_divisibility_weighted_residues {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (hdegree : F.totalDegree < p)
    (hF : MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0)
    (x : ι → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0)
    (E : ℕ) (hE : 2 * weightedResidueCount p F * E +
      3 * weightedResidueCount p F * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => eval (x i) (G j)) := by
  let i : ι := Classical.choice inferInstance
  apply plane_determinant_over_residue_family F G p Fact.out hdegree (residueLift p)
    (fun i j => (x i j : ZMod p)) x
    (fun a => planeResiduePolynomial_ne_zero p F hF _)
    (fun i j => residueLift_dvd_sub p (x i) j) hroot
    (weightedResidueCount_pos_of_point p F hF (x i) (hroot i)) E hE

end
end Erdos421
