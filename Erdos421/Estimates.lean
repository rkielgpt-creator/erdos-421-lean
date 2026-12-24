module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith


@[expose] public section

namespace Erdos421

/-- The manuscript's parameter choice gives the stated strict range. -/
theorem theta_range {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 90) :
    1 / 10 < 1 / 10 + ε ∧ 1 / 10 + ε < 1 / 9 := by constructor <;> linarith

/-- Arithmetic core of the at-most-one-crossed-region argument. -/
theorem at_most_one_region {k h L Λ : ℝ} (hL : 0 ≤ L)
    (hk : k ≤ 6 * (h + 2) * L) (hsep : (h - 1) * Λ < k)
    (hΛ : 120 * L ≤ Λ) : h < 2 := by
  by_contra hh
  have hh' : 2 ≤ h := le_of_not_gt hh
  have hmul : (h - 1) * (120 * L) ≤ (h - 1) * Λ :=
    mul_le_mul_of_nonneg_left hΛ (by linarith)
  have hhL : 2 * L ≤ h * L := mul_le_mul_of_nonneg_right hh' hL
  nlinarith

theorem one_region_length_bound {k h L : ℝ} (hL : 0 ≤ L)
    (hk : k ≤ 6 * (h + 2) * L) (hh : h ≤ 1) : k ≤ 18 * L := by
  nlinarith

/-- All powers appearing in the final certificate-interior mass bound save a power of N. -/
theorem interior_exponents {θ : ℝ} (hθ : θ < 1 / 9) :
    θ + 3 / 5 < 1 ∧ θ + 1 / 2 < 1 ∧ θ + 5 / 6 < 1 ∧
    θ + 2 / 3 < 1 ∧ 4 * θ + 1 / 2 < 1 ∧ 8 * θ < 1 := by
  constructor; linarith
  constructor; linarith
  constructor; linarith
  constructor; linarith
  constructor <;> linarith

theorem certificate_exponents {θ : ℝ} (hθ : θ < 1 / 9) :
    3 * θ + 1 / 2 < 5 / 6 ∧ 7 * θ < 5 / 6 ∧ (5 / 6 : ℝ) < 9 / 10 := by
  constructor; linarith
  constructor <;> linarith

theorem long_gap_exponent {ε : ℝ} (hε : 0 < ε) :
    1 - (1 / 10 + ε) < (9 / 10 : ℝ) := by linarith

/-- The buffered seed estimate needs only a small additional local count. -/
theorem buffered_seed {Hbase extra z base : ℝ}
    (hh : Hbase ≤ base) (hextra : extra ≤ base) (hz : base ≤ z) :
    Hbase + extra ≤ 2 * z := by linarith

/-- Algebra of the dyadic induction step; the shell estimate remains a hypothesis. -/
theorem dyadic_step {H Hhalf Nα halfα : ℝ}
    (hhalf : Hhalf ≤ halfα) (hshell : H - Hhalf ≤ Nα - halfα) :
    H ≤ Nα := by linarith

end Erdos421
