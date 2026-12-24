module

public import Erdos421.ElementaryAsymptotics


@[expose] public section

namespace Erdos421
open Filter Topology Finset

noncomputable def manuscriptRunConstant : ℝ := 19 / Real.log 2

theorem manuscriptRunConstant_pos : 0 < manuscriptRunConstant := by
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem manuscript_runCap_eq (N : ℕ) : runCapReal manuscriptRunConstant N = 19 * logScale N := by
  unfold runCapReal manuscriptRunConstant logScale
  ring

/-- This upper bound is independent of the starting cutoff and of the final set. -/
noncomputable def certificateMajorant (N : ℕ) : ℝ :=
  elementaryCertificateBudget manuscriptRunConstant N +
  ((ordinaryCurveCandidates N ⌊ellReal N⌋₊).card : ℝ) +
  ((pinnedCurveCandidates N ⌊runCapReal manuscriptRunConstant N⌋₊
    ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊).card : ℝ)

theorem certificateMajorant_power_saving (hcurve : CollisionCurveBound manuscriptTheta) {α : ℝ}
    (hα : 5 / 6 < α) (h₁ : 3 * manuscriptTheta + 1 / 2 < α)
    (h₂ : 2 * manuscriptTheta + 1 / 3 < α) (h₃ : 7 * manuscriptTheta + 1 / 12 < α) :
    Tendsto (fun N : ℕ => certificateMajorant N / (N : ℝ) ^ α) atTop (𝓝 0) := by
  have he := elementary_certificate_budget_power_saving manuscriptRunConstant hα
  have ho := ordinaryCurveCandidates_power_saving hcurve h₁ h₂ h₃
  have hp := pinnedCurveCandidates_power_saving hcurve manuscriptRunConstant manuscriptRunConstant_pos.le hα
  simpa only [certificateMajorant, add_div, add_zero] using (he.add ho).add hp

/-- The primary-count induction has exponent 9/10. -/
theorem certificateMajorant_seed_power_saving (hcurve : CollisionCurveBound manuscriptTheta) :
    Tendsto (fun N : ℕ => certificateMajorant N / (N : ℝ) ^ (9 / 10 : ℝ)) atTop (𝓝 0) := by
  apply certificateMajorant_power_saving hcurve <;> norm_num [manuscriptTheta]

/-- Multiplying the certificate count bound by a short-gap width is still o(N). -/
theorem certificateMajorant_interior_mass_saving (hcurve : CollisionCurveBound manuscriptTheta) :
    Tendsto (fun N : ℕ => ellReal N * certificateMajorant N / N) atTop (𝓝 0) := by
  have h := (certificateMajorant_power_saving (α := 1 - manuscriptTheta) hcurve
    (by norm_num [manuscriptTheta]) (by norm_num [manuscriptTheta])
    (by norm_num [manuscriptTheta]) (by norm_num [manuscriptTheta])).const_mul 2
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (N : ℝ) ^ (1 - manuscriptTheta) * (N : ℝ) ^ manuscriptTheta = N := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  have hne := (Real.rpow_pos_of_pos hn (1 - manuscriptTheta)).ne'
  unfold ellReal
  calc
    2 * (certificateMajorant N / (N : ℝ) ^ (1 - manuscriptTheta)) =
        (2 * (N : ℝ) ^ manuscriptTheta * certificateMajorant N) /
          ((N : ℝ) ^ (1 - manuscriptTheta) * (N : ℝ) ^ manuscriptTheta) := by
      have htheta := (Real.rpow_pos_of_pos hn manuscriptTheta).ne'
      field_simp [hne, htheta] <;> ring
    _ = _ := by rw [hp]

theorem eventually_short_selections_majorant (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ : ℕ,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      ((shortPrimaryEventsThrough (manuscriptParameters n₀) N).card : ℝ) ≤ certificateMajorant N := by
  filter_upwards [eventually_short_primary_count_cover M hM hJ,
    eventually_elementary_certificate_budget manuscriptRunConstant manuscriptRunConstant_pos.le]
    with N hshort hbudget
  intro n₀ hP hseed
  have hc := hshort n₀ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊ hP hseed
  have hb := hbudget (manuscriptParameters n₀) ⌊ellReal N⌋₊
  rw [manuscript_runCap_eq] at hb
  have hc' : ((shortPrimaryEventsThrough (manuscriptParameters n₀) N).card : ℝ) ≤
      ((certificateCandidates (manuscriptParameters n₀) N ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊
        ⌊ellReal N⌋₊ ⌊19 * logScale N⌋₊ ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊).card : ℝ) := Nat.cast_le.mpr hc
  simpa only [certificateMajorant, manuscript_runCap_eq] using hc'.trans hb

noncomputable def primaryShellMajorant (N : ℕ) : ℝ :=
  ((longShellGaps manuscriptTheta N).card : ℝ) + certificateMajorant N

theorem primaryShellMajorant_power_saving (hcurve : CollisionCurveBound manuscriptTheta) :
    Tendsto (fun N : ℕ => primaryShellMajorant N / (N : ℝ) ^ (9 / 10 : ℝ)) atTop (𝓝 0) := by
  have hl := long_gap_count_power_saving
    (show 0 < manuscriptTheta by norm_num [manuscriptTheta])
    (show manuscriptTheta ≤ 1 / 8 by norm_num [manuscriptTheta])
    (show 1 - manuscriptTheta < (9 / 10 : ℝ) by norm_num [manuscriptTheta])
    (longShellGaps_family manuscriptTheta)
  simpa only [primaryShellMajorant, add_div, add_zero] using hl.add (certificateMajorant_seed_power_saving hcurve)

theorem eventually_primary_shell_majorant (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ : ℕ,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      ((primaryCount (manuscriptParameters n₀) N - primaryCount (manuscriptParameters n₀) (N / 2) : ℕ) : ℝ) ≤
        primaryShellMajorant N := by
  filter_upwards [eventually_short_selections_majorant M hM hJ] with N hN
  intro n₀ hP hseed
  have hs := primary_shell_count n₀ N hP.start_three
  have hl := card_le_card (longGapsLocated_subset manuscriptTheta N)
  have hs' : ((primaryCount (manuscriptParameters n₀) N - primaryCount (manuscriptParameters n₀) (N / 2) : ℕ) : ℝ) ≤
      ((longGapsLocated manuscriptTheta N).card : ℝ) +
      ((shortPrimaryEventsThrough (manuscriptParameters n₀) N).card : ℝ) := by exact_mod_cast hs
  have hl' : ((longGapsLocated manuscriptTheta N).card : ℝ) ≤
      ((longShellGaps manuscriptTheta N).card : ℝ) := Nat.cast_le.mpr hl
  have hshort := hN n₀ hP hseed
  unfold primaryShellMajorant
  linarith

end Erdos421
