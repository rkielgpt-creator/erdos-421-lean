module

public import Erdos421.ResidueMultiplicityCount
public import Erdos421.GlobalDivisorBound


@[expose] public section

/-! An explicit integer exponent and the resulting global determinant bound.
The local valuation premise is derived from actual integer curve points.
The finite-field weighted point estimate remains an explicit premise. -/

namespace Erdos421
noncomputable section
open Finset MvPolynomial
open scoped Classical

def residueDeterminantExponent (m s : ℕ) : ℕ := s ^ 2 / (2 * m) - 2 * s

theorem residueDeterminantExponent_admissible (m s : ℕ) :
    residueDeterminantExponent m s = 0 ∨
      2 * m * residueDeterminantExponent m s + 3 * m * s ≤ s ^ 2 := by
  by_cases h : s ^ 2 / (2 * m) ≤ 2 * s
  · exact Or.inl (Nat.sub_eq_zero_of_le h)
  · right
    have heq := Nat.sub_add_cancel (le_of_not_ge h)
    have hdiv := Nat.mul_div_le (s ^ 2) (2 * m)
    dsimp [residueDeterminantExponent]
    nlinarith

theorem residueDeterminantExponent_lower (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    (s : ℝ) ^ 2 / (2 * m) - 3 * s ≤ residueDeterminantExponent m s := by
  have hq := Nat.lt_mul_div_succ (s ^ 2) (show 0 < 2 * m by omega)
  have he : s ^ 2 / (2 * m) ≤ residueDeterminantExponent m s + 2 * s :=
    by dsimp [residueDeterminantExponent]; omega
  have hq' : (s : ℝ) ^ 2 < 2 * m * ((s ^ 2 / (2 * m) : ℕ) + 1 : ℝ) := by
    exact_mod_cast hq
  have he' : ((s ^ 2 / (2 * m) : ℕ) : ℝ) ≤
      (residueDeterminantExponent m s : ℝ) + 2 * s := by exact_mod_cast he
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hbound : (s : ℝ) ^ 2 / (2 * m) <
      ((s ^ 2 / (2 * m) : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hq')
  linarith

theorem plane_determinant_residue_exponent {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime] (hdegree : F.totalDegree < p)
    (hF : MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0)
    (x : ι → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0) :
    (p : ℤ) ^ residueDeterminantExponent (weightedResidueCount p F) (Fintype.card ι) ∣
      Matrix.det (fun i j => eval (x i) (G j)) := by
  rcases residueDeterminantExponent_admissible (weightedResidueCount p F) (Fintype.card ι)
    with h | h
  · rw [h, pow_zero]; exact one_dvd _
  · exact plane_determinant_divisibility_weighted_residues F G p hdegree hF x hroot _ h

theorem plane_determinant_residue_exponent_lower {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (F : MvPolynomial (Fin 2) ℤ) (p : ℕ) [Fact p.Prime]
    (hF : MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0)
    (x : ι → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0)
    (b : ℝ) (hb : (weightedResidueCount p F : ℝ) ≤ b) :
    (Fintype.card ι : ℝ) ^ 2 / (2 * b) - 3 * Fintype.card ι ≤
      residueDeterminantExponent (weightedResidueCount p F) (Fintype.card ι) := by
  let i : ι := Classical.choice inferInstance
  have hm := weightedResidueCount_pos_of_point p F hF (x i) (hroot i)
  apply le_trans _ (residueDeterminantExponent_lower _ _ hm Fintype.card_pos)
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast (show 0 < 2 *
    weightedResidueCount p F by omega)) (mul_le_mul_of_nonneg_left hb (by norm_num))

end
end Erdos421
