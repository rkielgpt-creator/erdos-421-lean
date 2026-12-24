module

public import Erdos421.SelectionCounts
public import Erdos421.CurveAsymptotics


@[expose] public section

namespace Erdos421
open Filter Topology Finset

noncomputable def elementaryCertificateBudget (A : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (3 / 5 : ℝ) * (Real.log N / Real.log 2 + 1) +
  (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N / Real.log 2) +
  2 * (N : ℝ) ^ (5 / 6 : ℝ) * (runCapReal A N) ^ 2 +
  2 * (N : ℝ) ^ (2 / 3 : ℝ) * (runCapReal A N) ^ 3

theorem elementary_certificate_budget_power_saving (A : ℝ) {α : ℝ} (hα : 5 / 6 < α) :
    Tendsto (fun N : ℕ => elementaryCertificateBudget A N / (N : ℝ) ^ α) atTop (𝓝 0) := by
  have h11 := (power_log_ratio_tendsto_zero 1 (show (3 / 5 : ℝ) < α by linarith)).const_mul (1 / Real.log 2)
  have h10 := power_log_ratio_tendsto_zero 0 (show (3 / 5 : ℝ) < α by linarith)
  have h2 := (power_log_ratio_tendsto_zero 1 (show (1 / 2 : ℝ) < α by linarith)).const_mul (1 / Real.log 2)
  have h3 := (power_log_ratio_tendsto_zero 4 hα).const_mul (2 * A ^ 2)
  have h4 := (power_log_ratio_tendsto_zero 6 (show (2 / 3 : ℝ) < α by linarith)).const_mul (2 * A ^ 3)
  have h := ((((h11.add h10).add h2).add h3).add h4).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [mul_zero, add_zero] at h
  convert h using 1
  ext N
  simp only [Function.comp_def, elementaryCertificateBudget, runCapReal, pow_zero, pow_one]
  ring

theorem nat_sqrt_le_rpow (N : ℕ) : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (show (0 : ℝ) ≤ (Nat.sqrt N : ℝ) from Nat.cast_nonneg _)
    (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) < 2)).mpr
  rw [Real.rpow_two]
  exact_mod_cast Nat.sqrt_le' N

/-- The elementary certificate counts have a common explicit bound independent
of the initial cutoff and of the kept set. -/
theorem eventually_elementary_certificate_budget (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, ∀ P : SweepParameters, ∀ L : ℕ,
      ((certificateCandidates P N ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ L
        ⌊runCapReal A N⌋₊ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊).card : ℝ) ≤
      elementaryCertificateBudget A N + ((ordinaryCurveCandidates N L).card : ℝ) +
        ((pinnedCurveCandidates N ⌊runCapReal A N⌋₊ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊).card : ℝ) := by
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hlarge, eventually_ge_atTop 1] with N hlarge hN
  intro P L
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hn
  have hr : 0 ≤ runCapReal A N := mul_nonneg hA (sq_nonneg _)
  have hK : (⌊runCapReal A N⌋₊ : ℝ) ≤ runCapReal A N := Nat.floor_le hr
  have hK2 := pow_le_pow_left₀ (Nat.cast_nonneg ⌊runCapReal A N⌋₊) hK 2
  have hK3 := pow_le_pow_left₀ (Nat.cast_nonneg ⌊runCapReal A N⌋₊) hK 3
  have ht := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 3 : ℝ))
  have hTup : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
  have hTlo : (N : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3 : ℝ))
    linarith
  have hTpos : 0 < ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
    have hTpos' : (0 : ℝ) < (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast hTpos'
  have hsqrt := nat_sqrt_le_rpow N
  have hlog := natLog_le_realLog N
  have hlogpos : 0 ≤ Real.log N / Real.log 2 := div_nonneg (Real.log_nonneg hn) (Real.log_pos (by norm_num)).le
  have hX := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 5 : ℝ))
  have hX3 : (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 5 : ℝ) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊) hX 3
    have heq : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 3 = (N : ℝ) ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hnp.le]
      norm_num
    exact hp.trans_eq heq
  have ha := mul_le_mul hX3 (add_le_add_right hlog 1) (by positivity) (Real.rpow_nonneg hnp.le _)
  have hb := mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (Real.rpow_nonneg hnp.le _)
  have h56 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hnp]
    norm_num
  have hc0 := mul_le_mul (mul_le_mul hsqrt hTup (by positivity) (Real.rpow_nonneg hnp.le _)) hK2
    (by positivity) (by positivity)
  have hc : (Nat.sqrt N : ℝ) * ((⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) + 1) * (⌊runCapReal A N⌋₊ : ℝ) ^ 2 ≤
      2 * (N : ℝ) ^ (5 / 6 : ℝ) * (runCapReal A N) ^ 2 := by
    convert hc0 using 1
    rw [← h56]
    ring
  have hnprod : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = N := by
    rw [← Real.rpow_add hnp]
    norm_num
  have hlargeprod : (N : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) * (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hTlo (Real.rpow_nonneg hnp.le (2 / 3 : ℝ))
    rw [hnprod] at hm
    nlinarith
  have hg : (N : ℝ) * (⌊runCapReal A N⌋₊ : ℝ) ^ 3 / (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤
      2 * (N : ℝ) ^ (2 / 3 : ℝ) * (runCapReal A N) ^ 3 := by
    apply (div_le_iff₀ (by exact_mod_cast hTpos : (0 : ℝ) < (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ))).mpr
    have hm := mul_le_mul hlargeprod hK3 (by positivity) (by positivity)
    nlinarith
  have hall := certificateCandidates_card_budget P N ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ L
    ⌊runCapReal A N⌋₊ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ hTpos
  unfold elementaryCertificateBudget
  linarith

end Erdos421
