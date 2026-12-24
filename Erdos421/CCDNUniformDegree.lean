module

public import Erdos421.CurveDegreeEndpoints
public import Erdos421.ScaleEstimates


@[expose] public section

namespace Erdos421
open Filter Topology Real

noncomputable def ccdnCubicConstant : ℝ := 8 + 64 * Real.exp 1

theorem ccdnCubicConstant_pos : 0 < ccdnCubicConstant := by
  unfold ccdnCubicConstant
  positivity

theorem eventually_ccdn_cubic_degree_bound :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℝ, 2 ≤ d →
      d ≤ 4 * (N : ℝ) ^ manuscriptTheta →
      d ^ (3 : ℕ) * (N : ℝ) ^ (1 / d) ≤
        ccdnCubicConstant * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hlim := (log_pow_div_rpow_tendsto_zero 1
    (show 0 < manuscriptTheta by norm_num [manuscriptTheta])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hN hsmall
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hn
  have hp : 0 < (N : ℝ) ^ manuscriptTheta := rpow_pos_of_pos hn0 _
  have hlog : log N ≤ (N : ℝ) ^ manuscriptTheta := by
    change (log N) ^ 1 / (N : ℝ) ^ manuscriptTheta < 1 at hsmall
    simpa only [pow_one] using ((div_lt_one hp).mp hsmall).le
  have hD : 0 < 4 * (N : ℝ) ^ manuscriptTheta := by positivity
  have hexp : (N : ℝ) ^ (1 / (4 * (N : ℝ) ^ manuscriptTheta)) ≤ exp 1 := by
    rw [rpow_def_of_pos hn0]
    apply exp_le_exp.mpr
    rw [← div_eq_mul_one_div]
    exact (div_le_one hD).mpr (by linarith)
  have hpower : ((N : ℝ) ^ manuscriptTheta) ^ (3 : ℕ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← rpow_mul_natCast hn0.le]
    apply rpow_le_rpow_of_exponent_le hn
    norm_num [manuscriptTheta]
  intro d hd hdD
  have hend := degree_term_le_endpoints (by norm_num : (0 : ℝ) < 2) hd hdD hn 3
  apply hend.trans
  apply max_le
  · norm_num only [OfNat.ofNat, pow_succ, pow_zero, mul_one]
    have hc : (8 : ℝ) ≤ ccdnCubicConstant := by
      unfold ccdnCubicConstant
      have := Real.exp_pos (1 : ℝ)
      linarith
    exact mul_le_mul_of_nonneg_right hc (rpow_nonneg hn0.le _)
  · have hmul := mul_le_mul hpower hexp (rpow_nonneg hn0.le _) (rpow_nonneg hn0.le _)
    have h64 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 64)
    have hc : 64 * exp 1 ≤ ccdnCubicConstant := by unfold ccdnCubicConstant; linarith
    calc
      _ = 64 * (((N : ℝ) ^ manuscriptTheta) ^ (3 : ℕ) *
          (N : ℝ) ^ (1 / (4 * (N : ℝ) ^ manuscriptTheta))) := by ring
      _ ≤ 64 * ((N : ℝ) ^ (1 / 2 : ℝ) * exp 1) := h64
      _ ≤ ccdnCubicConstant * (N : ℝ) ^ (1 / 2 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hc (rpow_nonneg hn0.le (1 / 2 : ℝ))]

theorem ccdn_quartic_degree_bound {N d k : ℝ} (hN : 1 ≤ N)
    (hd : 2 ≤ d) (hdk : d ≤ 2 * k) :
    d ^ (4 : ℕ) * N ^ (1 / d) ≤
      16 * N ^ (1 / 2 : ℝ) + 16 * k ^ (4 : ℕ) * N ^ (1 / k) := by
  have hk : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hpow : N ^ (1 / (2 * k)) ≤ N ^ (1 / k) := by
    apply rpow_le_rpow_of_exponent_le hN
    exact one_div_le_one_div_of_le hk (by linarith)
  have hend := degree_term_le_endpoints (by norm_num : (0 : ℝ) < 2) hd hdk hN 4
  apply hend.trans
  apply max_le
  · norm_num only [OfNat.ofNat, pow_succ, pow_zero, mul_one]
    have hz : 0 ≤ 16 * k ^ (4 : ℕ) * N ^ (1 / k) := by positivity
    linarith
  · have hm := mul_le_mul_of_nonneg_left hpow
      (by positivity : (0 : ℝ) ≤ (2 * k) ^ (4 : ℕ))
    have hz : 0 ≤ 16 * N ^ (1 / 2 : ℝ) := by positivity
    nlinarith

end Erdos421
