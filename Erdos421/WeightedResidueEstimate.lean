module

public import Erdos421.PlanePointMultiplicity
public import Erdos421.GlobalCurveDeterminant


@[expose] public section

/-! The weighted local estimate needed for the global determinant follows
from an ordinary finite-field point estimate. The singular contribution and
its dependence on the degree are proved here. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

theorem weightedResidueCount_eq_sum (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ) : weightedResidueCount p F =
      ∑ a : Fin 2 → ZMod p, planePointMultiplicity (MvPolynomial.map (Int.castRingHom _) F) a := by
  unfold weightedResidueCount
  apply sum_congr rfl
  intro a _
  simp only [planeResidueMultiplicity, planeResiduePolynomial, planeTranslation_map,
    planePointMultiplicity, Int.coe_castRingHom, residueLift_cast]

theorem weightedResidueCount_le_point_count (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ)
    (hF : Irreducible (MvPolynomial.map (Int.castRingHom (ZMod p)) F))
    (hp : F.totalDegree < p) : weightedResidueCount p F ≤
      (univ.filter fun a : Fin 2 → ZMod p =>
        eval a (MvPolynomial.map (Int.castRingHom _) F) = 0).card + F.totalDegree ^ 3 := by
  let P := MvPolynomial.map (Int.castRingHom (ZMod p)) F
  have hd : P.totalDegree ≤ F.totalDegree := plane_map_degree_le _ F
  rw [weightedResidueCount_eq_sum]
  apply (prime_field_weighted_point_bound p P hF (hd.trans_lt hp)).trans
  apply Nat.add_le_add_left
  calc
    P.totalDegree * (P.totalDegree * (P.totalDegree - 1)) ≤
        F.totalDegree * (F.totalDegree * F.totalDegree) :=
      Nat.mul_le_mul hd (Nat.mul_le_mul hd ((Nat.sub_le _ _).trans hd))
    _ = F.totalDegree ^ 3 := by ring

theorem weightedResidueCount_sharp_of_point_count (p : ℕ) [Fact p.Prime]
    (F : MvPolynomial (Fin 2) ℤ)
    (hF : Irreducible (MvPolynomial.map (Int.castRingHom (ZMod p)) F))
    (hp : 27 * F.totalDegree ^ 4 < p) (c : ℝ)
    (hcount : ((univ.filter fun a : Fin 2 → ZMod p =>
        eval a (MvPolynomial.map (Int.castRingHom _) F) = 0).card : ℝ) ≤
      (p : ℝ) + c * F.totalDegree ^ 2 * Real.sqrt p) :
    (weightedResidueCount p F : ℝ) ≤
      (p : ℝ) + (c + 1) * F.totalDegree ^ 2 * Real.sqrt p := by
  have hd4 : F.totalDegree ≤ F.totalDegree ^ 4 := Nat.le_pow (by decide)
  have hdegree : F.totalDegree < p := by omega
  have h := weightedResidueCount_le_point_count p F hF hdegree
  have h' : (weightedResidueCount p F : ℝ) ≤
      ((univ.filter fun a : Fin 2 → ZMod p =>
        eval a (MvPolynomial.map (Int.castRingHom _) F) = 0).card : ℝ) +
      (F.totalDegree : ℝ) ^ 3 := by exact_mod_cast h
  have hsqrt : (F.totalDegree : ℝ) ≤ Real.sqrt p := by
    have hd2 : F.totalDegree ≤ F.totalDegree ^ 2 := Nat.le_pow (by decide)
    have hd2' : (F.totalDegree : ℝ) ≤ (F.totalDegree : ℝ) ^ 2 := by exact_mod_cast hd2
    exact hd2'.trans ((sqrt_degree_threshold F.totalDegree).trans
      (Real.sqrt_le_sqrt (by exact_mod_cast hp.le)))
  have herror := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg (F.totalDegree : ℝ))
  nlinarith

theorem global_curve_determinant_of_point_count {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ F.totalDegree) (x : ι → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0)
    (hdet : Matrix.det (fun i j => eval (x i) (G j)) ≠ 0)
    (bad : Finset ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hred : ∀ p ∈ goodPrimes (27 * F.totalDegree ^ 4) (Fintype.card ι) bad,
      Irreducible (MvPolynomial.map (Int.castRingHom (ZMod p)) F))
    (hcount : ∀ (p : ℕ) (hp : p.Prime),
      p ∈ goodPrimes (27 * F.totalDegree ^ 4) (Fintype.card ι) bad →
      @Fintype.card {a : Fin 2 → ZMod p //
        eval a (MvPolynomial.map (Int.castRingHom _) F) = 0}
        (by letI : Fact p.Prime := ⟨hp⟩; infer_instance) ≤
      (p : ℝ) + c * F.totalDegree ^ 2 * Real.sqrt p) :
    (Fintype.card ι : ℝ) ^ 2 / 2 * (Real.log (Fintype.card ι) -
      4 * Real.log F.totalDegree - badPrimeWeight bad -
      (Real.log 27 + 2 * mertensFirstConstant + 16 * (c + 1) + 12)) ≤
        Real.log ((Matrix.det (fun i j => eval (x i) (G j))).natAbs : ℝ) := by
  apply global_curve_determinant_bound F G hd x hroot hdet bad (c + 1) (by linarith)
    (fun p hp => (hred p hp).ne_zero)
  intro p hp hgood
  letI : Fact p.Prime := ⟨hp⟩
  apply weightedResidueCount_sharp_of_point_count p F (hred p hgood)
    (mem_filter.mp hgood).2.1 c
  simpa only [Fintype.card_subtype, ← card_filter] using hcount p hp hgood

end
end Erdos421
