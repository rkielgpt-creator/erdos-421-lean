module

public import Erdos421.CurveCounts
public import Erdos421.ScaleEstimates


@[expose] public section

namespace Erdos421
open Filter Topology

/-- For every exponent above the three displayed powers, the ordinary curve
budget, even with the maximal ordinary length, is negligible. -/
theorem ordinary_curve_budget_power_saving {α : ℝ}
    (h₁ : 3 * manuscriptTheta + 1 / 2 < α)
    (h₂ : 2 * manuscriptTheta + 1 / 3 < α)
    (h₃ : 7 * manuscriptTheta + 1 / 12 < α) :
    Tendsto (fun N : ℕ => (ellReal N) ^ 2 * curveDegreeBudget N (ellReal N) /
      (N : ℝ) ^ α) atTop (𝓝 0) := by
  have h11 := (power_log_ratio_tendsto_zero 1 h₁).const_mul 8
  have h10 := (power_log_ratio_tendsto_zero 0 h₁).const_mul 8
  have h20 := (power_log_ratio_tendsto_zero 0 h₂).const_mul (4 * 11 ^ (5 : ℕ))
  have h30 := (power_log_ratio_tendsto_zero 0 h₃).const_mul 128
  have h := (((h11.add h10).add h20).add h30).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow (k : ℕ) : ((N : ℝ) ^ manuscriptTheta) ^ k = (N : ℝ) ^ (k * manuscriptTheta) := by
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    ring
  have hmul (a b : ℝ) : (N : ℝ) ^ (a + b) = (N : ℝ) ^ a * (N : ℝ) ^ b := Real.rpow_add hn a b
  simp only [Function.comp_def, curveDegreeBudget, ellReal, pow_zero, pow_one]
  rw [hmul (3 * manuscriptTheta) (1 / 2), hmul (2 * manuscriptTheta) (1 / 3),
    hmul (7 * manuscriptTheta) (1 / 12)]
  have hp3 := hpow 3
  have hp2 := hpow 2
  have hp7 := hpow 7
  norm_num only [Nat.cast_ofNat] at hp3 hp2 hp7
  rw [← hp3, ← hp2, ← hp7]
  ring

/-- Both the bootstrap and the certificate-interior mass use this one exponent. -/
theorem ordinary_curve_budget_density_power_saving :
    Tendsto (fun N : ℕ => (ellReal N) ^ 2 * curveDegreeBudget N (ellReal N) /
      (N : ℝ) ^ (1 - manuscriptTheta)) atTop (𝓝 0) := by
  apply ordinary_curve_budget_power_saving <;> norm_num [manuscriptTheta]

/-- A polylogarithmic run-length cap. -/
noncomputable def runCapReal (A x : ℝ) : ℝ := A * (Real.log x) ^ 2

/-- The small-hole curve budget after allowing all pinned parameter tuples. -/
noncomputable def pinnedCurveBudgetReal (A : ℝ) (N : ℕ) : ℝ :=
  (runCapReal A N) ^ 2 * (2 * runCapReal A N) * (2 * (N : ℝ) ^ (1 / 3 : ℝ)) *
    curveDegreeBudget N (2 * runCapReal A N)

theorem pinned_curve_budget_power_saving (A : ℝ) {α : ℝ} (hα : 5 / 6 < α) :
    Tendsto (fun N : ℕ => pinnedCurveBudgetReal A N / (N : ℝ) ^ α) atTop (𝓝 0) := by
  have h₁ := (power_log_ratio_tendsto_zero 9 hα).const_mul (8 * A ^ 4)
  have h₂ := (power_log_ratio_tendsto_zero 8 hα).const_mul (8 * A ^ 4)
  have h₃ := (power_log_ratio_tendsto_zero 6 (show (2 / 3 : ℝ) < α by linarith)).const_mul
    (4 * 11 ^ (5 : ℕ) * A ^ 3)
  have h₄ := (power_log_ratio_tendsto_zero 16 (show (5 / 12 : ℝ) < α by linarith)).const_mul
    (128 * A ^ 8)
  have h := (((h₁.add h₂).add h₃).add h₄).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h56 : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn]
    norm_num
  have h23 : (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn]
    norm_num
  have h512 : (N : ℝ) ^ (5 / 12 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add hn]
    norm_num
  simp only [Function.comp_def, pinnedCurveBudgetReal, runCapReal, curveDegreeBudget, h56, h23, h512]
  ring

theorem pinned_curve_budget_density_power_saving (A : ℝ) :
    Tendsto (fun N : ℕ => pinnedCurveBudgetReal A N / (N : ℝ) ^ (1 - manuscriptTheta))
      atTop (𝓝 0) := by
  apply pinned_curve_budget_power_saving
  norm_num [manuscriptTheta]

/-- Monotonicity lets floor length caps inherit the real budget estimates. -/
theorem curveDegreeBudget_mono {N : ℕ} (hN : 1 ≤ N) :
    MonotoneOn (curveDegreeBudget N) (Set.Ici 0) := by
  intro A hA B _ hAB
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N + 1 := by have := Real.log_nonneg hn; linarith
  have hpow := pow_le_pow_left₀ hA hAB 5
  unfold curveDegreeBudget
  exact add_le_add
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hl) _)
    (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- The ordinary higher-length candidate count is negligible both for the seed
bootstrap and, after multiplying by the short-gap width, for deleted mass. -/
theorem ordinaryCurveCandidates_power_saving (hcurve : CollisionCurveBound manuscriptTheta) {α : ℝ}
    (h₁ : 3 * manuscriptTheta + 1 / 2 < α)
    (h₂ : 2 * manuscriptTheta + 1 / 3 < α)
    (h₃ : 7 * manuscriptTheta + 1 / 12 < α) :
    Tendsto (fun N : ℕ => ((ordinaryCurveCandidates N ⌊ellReal N⌋₊).card : ℝ) /
      (N : ℝ) ^ α) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := eventually_ordinaryCurveCandidates_bound hcurve
  have hz := (ordinary_curve_budget_power_saving h₁ h₂ h₃).const_mul C
  simp only [mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hz
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have he : 0 ≤ ellReal N := by unfold ellReal; positivity
  have hfloor : (⌊ellReal N⌋₊ : ℝ) ≤ ellReal N := Nat.floor_le he
  have hcount := hN _ hfloor
  have hbudget := curveDegreeBudget_mono hN1 (by change (0 : ℝ) ≤ (⌊ellReal N⌋₊ : ℝ); positivity) he hfloor
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg ⌊ellReal N⌋₊) hfloor 2
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hsq hC.le) hbudget
    (curveDegreeBudget_nonneg hN1 (Nat.cast_nonneg _)) (by positivity)
  have hdiv := div_le_div_of_nonneg_right (hcount.trans hprod)
    (Real.rpow_nonneg (Nat.cast_nonneg N) α)
  convert hdiv using 1
  ring

/-- Every fixed polylogarithmic cap is eventually smaller than the gap scale. -/
theorem eventually_runCap_small (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, runCapReal A N ≤ (N : ℝ) ^ manuscriptTheta := by
  have h := ((log_pow_div_rpow_tendsto_zero 2
    (show 0 < manuscriptTheta by norm_num [manuscriptTheta])).const_mul A).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1, h.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hN hlt
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp := Real.rpow_pos_of_pos hn manuscriptTheta
  have heq : A * ((Real.log N) ^ 2 / (N : ℝ) ^ manuscriptTheta) =
      runCapReal A N / (N : ℝ) ^ manuscriptTheta := by unfold runCapReal; ring
  change A * ((Real.log N) ^ 2 / (N : ℝ) ^ manuscriptTheta) < 1 at hlt
  rw [heq] at hlt
  exact (div_lt_one hp).mp hlt |>.le

theorem pinnedCurveCandidates_power_saving (hcurve : CollisionCurveBound manuscriptTheta)
    (A : ℝ) (hA : 0 ≤ A) {α : ℝ} (hα : 5 / 6 < α) :
    Tendsto (fun N : ℕ =>
      ((pinnedCurveCandidates N ⌊runCapReal A N⌋₊ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊).card : ℝ) /
        (N : ℝ) ^ α) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := eventually_pinnedCurveCandidates_bound hcurve
  have hz := (pinned_curve_budget_power_saving A hα).const_mul C
  simp only [mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hz
  filter_upwards [hbound, eventually_runCap_small A, eventually_ge_atTop 1] with N hN hsmall hN1
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hr : 0 ≤ runCapReal A N := mul_nonneg hA (sq_nonneg _)
  have hK : (⌊runCapReal A N⌋₊ : ℝ) ≤ runCapReal A N := Nat.floor_le hr
  have h2K := mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 2)
  have ht := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 3 : ℝ))
  have hT : (⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hp := Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    linarith
  have hdegree : 2 * (⌊runCapReal A N⌋₊ : ℝ) ≤ 2 * (N : ℝ) ^ manuscriptTheta := by linarith
  have hcount := hN ⌊runCapReal A N⌋₊ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ hdegree
  have hbudget := curveDegreeBudget_mono hN1
    (by change (0 : ℝ) ≤ 2 * (⌊runCapReal A N⌋₊ : ℝ); positivity)
    (by change (0 : ℝ) ≤ 2 * runCapReal A N; positivity) h2K
  have hsquare := pow_le_pow_left₀ (Nat.cast_nonneg ⌊runCapReal A N⌋₊) hK 2
  have hparam := mul_le_mul
    (mul_le_mul hsquare h2K (by positivity) (sq_nonneg _)) hT (by positivity) (by positivity)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hparam hC.le) hbudget
    (curveDegreeBudget_nonneg hN1 (by positivity)) (by positivity)
  have hdiv := div_le_div_of_nonneg_right (hcount.trans hprod)
    (Real.rpow_nonneg (Nat.cast_nonneg N) α)
  unfold pinnedCurveBudgetReal
  convert hdiv using 1
  ring

end Erdos421
