module

public import Erdos421.ScaleEstimates


@[expose] public section

namespace Erdos421
open Filter Topology Real

noncomputable def jiaRate (N : ℕ) : ℝ := (N : ℝ) / (Real.log N) ^ (11 : ℕ)

theorem jiaRate_pos {N : ℕ} (hN : 2 ≤ N) : 0 < jiaRate N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  unfold jiaRate
  exact div_pos (by linarith) (pow_pos (Real.log_pos hn) _)

theorem eventually_jiaRate_large (A : ℝ) : ∀ᶠ N : ℕ in atTop, A ≤ jiaRate N := by
  have hlim := (log_pow_div_rpow_tendsto_zero 11 (by norm_num : (0 : ℝ) < 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha : 0 < 1 / (|A| + 1) := by positivity
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (eventually_lt_nhds ha)]
    with N hN hsmall
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0 : ℝ) < N := by linarith
  have hp : 0 < (log N) ^ (11 : ℕ) := pow_pos (log_pos hn) _
  change (log N) ^ (11 : ℕ) / (N : ℝ) ^ (1 : ℝ) < 1 / (|A| + 1) at hsmall
  rw [rpow_one] at hsmall
  have hcross := (div_lt_div_iff₀ hn0 (by positivity : (0 : ℝ) < |A| + 1)).mp hsmall
  unfold jiaRate
  apply (le_div_iff₀ hp).mpr
  have hA : A ≤ |A| + 1 := by linarith [le_abs_self A]
  nlinarith [mul_le_mul_of_nonneg_right hA hp.le]

theorem half_log_lower {N : ℕ} (hN : 6 ≤ N) :
    Real.log N - Real.log 3 ≤ Real.log (N / 2 : ℕ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hthird : (N : ℝ) / 3 ≤ (N / 2 : ℕ) := by
    have hh : N ≤ 3 * (N / 2) := by omega
    have hhR : (N : ℝ) ≤ 3 * (N / 2 : ℕ) := by exact_mod_cast hh
    linarith
  have hlog := log_le_log (div_pos hn (by norm_num)) hthird
  simpa [log_div hn.ne' (by norm_num : (3 : ℝ) ≠ 0)] using hlog

theorem eventually_half_log_close :
    ∀ᶠ N : ℕ in atTop, (99 / 100 : ℝ) * Real.log N ≤ Real.log (N / 2 : ℕ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6, hlog.eventually_ge_atTop (100 * Real.log 3)]
    with N hN hlarge
  have hh := half_log_lower hN
  linarith

theorem eventually_jiaRate_half_contraction :
    ∀ᶠ N : ℕ in atTop, jiaRate (N / 2) ≤ (3 / 4 : ℝ) * jiaRate N := by
  filter_upwards [eventually_ge_atTop 6, eventually_half_log_close] with N hN hlog
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hm : (1 : ℝ) < (N / 2 : ℕ) := by exact_mod_cast (show 1 < N / 2 by omega)
  have hp : 0 < (log N) ^ (11 : ℕ) := pow_pos (log_pos hn) _
  have hq : 0 < (log (N / 2 : ℕ)) ^ (11 : ℕ) := pow_pos (log_pos hm) _
  have hpows := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 99 / 100 * log N) hlog 11
  rw [mul_pow] at hpows
  have hratio : (2 / 3 : ℝ) * (log N) ^ (11 : ℕ) ≤ (log (N / 2 : ℕ)) ^ (11 : ℕ) := by
    have hc : (2 / 3 : ℝ) ≤ (99 / 100 : ℝ) ^ (11 : ℕ) := by norm_num
    exact (mul_le_mul_of_nonneg_right hc hp.le).trans hpows
  have hhalf : (N / 2 : ℕ) * (2 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self N 2)
  unfold jiaRate
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hq hp).mpr
  have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith [mul_le_mul_of_nonneg_right hhalf hp.le]

theorem jiaRate_initial_bound {N N₀ : ℕ} (hN : 2 ≤ N) (hNN₀ : N ≤ N₀) :
    (N : ℝ) ≤ max 1 ((Real.log N₀) ^ (11 : ℕ)) * jiaRate N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < N) (Nat.cast_le.mpr hNN₀)
  have hpow := pow_le_pow_left₀ (Real.log_pos hn).le hlog 11
  have hM : (Real.log N) ^ (11 : ℕ) ≤ max 1 ((Real.log N₀) ^ (11 : ℕ)) :=
    hpow.trans (le_max_right _ _)
  unfold jiaRate
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (Real.log_pos hn) _)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ N)]

end Erdos421
