module

public import Erdos421.PrimeLogSums
public import Mathlib.Analysis.PSeries


@[expose] public section

/-! The total correction from higher prime powers in the elementary proof of
Mertens' first theorem is uniformly bounded by a convergent positive series. -/

namespace Erdos421
noncomputable section
open Finset Filter
open scoped Topology

def primePowerCorrection (n : ℕ) : ℝ :=
  Real.log n / ((n : ℝ) * (n - 1 : ℝ))

theorem primePowerCorrection_nonneg (n : ℕ) : 0 ≤ primePowerCorrection n := by
  by_cases hn : n = 0
  · simp [primePowerCorrection, hn]
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact div_nonneg (Real.log_nonneg h) (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h))

theorem primePowerCorrection_le_rpow (n : ℕ) (hn : 2 ≤ n) :
    primePowerCorrection n ≤ 4 * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  have hlog := Real.log_natCast_le_rpow_div n (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpow : (n : ℝ) ^ (-3 / 2 : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    norm_num
  have hden : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * (n - 1)) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hden
    (Real.rpow_nonneg hx0.le (-3 / 2 : ℝ))
  apply (div_le_iff₀ (mul_pos hx0 (by linarith : (0 : ℝ) < n - 1))).mpr
  nlinarith

theorem summable_primePowerCorrection : Summable primePowerCorrection := by
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => 4 * (n : ℝ) ^ (-3 / 2 : ℝ))
    ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 4)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (primePowerCorrection_nonneg n)]
  exact primePowerCorrection_le_rpow n hn

def primePowerCorrectionConstant : ℝ := ∑' n, primePowerCorrection n

theorem primePowerCorrectionConstant_nonneg : 0 ≤ primePowerCorrectionConstant :=
  tsum_nonneg primePowerCorrection_nonneg

theorem primePowerCorrection_sum_le (S : Finset ℕ) :
    ∑ n ∈ S, primePowerCorrection n ≤ primePowerCorrectionConstant :=
  summable_primePowerCorrection.sum_le_tsum S (fun n _ => primePowerCorrection_nonneg n)

end
end Erdos421
