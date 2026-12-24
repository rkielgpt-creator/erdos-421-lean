module

public import Erdos421.ResidueDeterminantExponent


@[expose] public section

/-! The geometric local determinant estimate and elementary prime sums
combined. The only local counting assumption is the displayed weighted
finite-field estimate; local valuation inequalities are no longer assumed. -/

namespace Erdos421
noncomputable section
open Finset MvPolynomial
open scoped Classical

def curveDeterminantExponent (F : MvPolynomial (Fin 2) ℤ) (s p : ℕ) : ℕ :=
  if hp : p.Prime then
    residueDeterminantExponent (@weightedResidueCount p ⟨hp⟩ F) s else 0

theorem curveDeterminantExponent_prime (F : MvPolynomial (Fin 2) ℤ) (s p : ℕ)
    [Fact p.Prime] : curveDeterminantExponent F s p =
      residueDeterminantExponent (weightedResidueCount p F) s := by
  simp only [curveDeterminantExponent, dif_pos (Fact.out : p.Prime)]

theorem global_curve_determinant_bound {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ F.totalDegree) (x : ι → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0)
    (hdet : Matrix.det (fun i j => eval (x i) (G j)) ≠ 0)
    (bad : Finset ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hred : ∀ p ∈ goodPrimes (27 * F.totalDegree ^ 4) (Fintype.card ι) bad,
      MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0)
    (hcount : ∀ (p : ℕ) (hp : p.Prime),
      p ∈ goodPrimes (27 * F.totalDegree ^ 4) (Fintype.card ι) bad →
      (@weightedResidueCount p ⟨hp⟩ F : ℝ) ≤
        (p : ℝ) + c * F.totalDegree ^ 2 * Real.sqrt p) :
    (Fintype.card ι : ℝ) ^ 2 / 2 * (Real.log (Fintype.card ι) -
      4 * Real.log F.totalDegree - badPrimeWeight bad -
      (Real.log 27 + 2 * mertensFirstConstant + 16 * c + 12)) ≤
        Real.log ((Matrix.det (fun i j => eval (x i) (G j))).natAbs : ℝ) := by
  rw [show (12 : ℝ) = 4 * 3 by norm_num]
  apply global_log_divisor_degree_bound F.totalDegree (Fintype.card ι) bad hd
    Fintype.card_pos c 3 hc (by norm_num) _ hdet (curveDeterminantExponent F (Fintype.card ι))
  · intro p hp
    have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    letI : Fact p.Prime := ⟨hprime⟩
    have hd4 : F.totalDegree ≤ F.totalDegree ^ 4 := Nat.le_pow (by decide)
    have hdegree : F.totalDegree < p := by
      have hlarge := (mem_filter.mp hp).2.1
      omega
    rw [curveDeterminantExponent_prime]
    exact plane_determinant_residue_exponent F G p hdegree (hred p hp) x hroot
  · intro p hp
    have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    letI : Fact p.Prime := ⟨hprime⟩
    rw [curveDeterminantExponent_prime]
    exact plane_determinant_residue_exponent_lower F p (hred p hp) x hroot _ (hcount p hprime hp)

end
end Erdos421
