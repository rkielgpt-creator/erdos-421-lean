module
public import Mathlib.Algebra.Order.Floor.Semifield

public import Erdos421.PrimaryBootstrap
public import Erdos421.DeletedMass
public import Erdos421.DyadicDensity
public import Erdos421.Paper


@[expose] public section

namespace Erdos421
open Filter Topology Finset

/-- Rescaling a zero-density real mass function by an integer preserves the limit. -/
theorem scaled_mass_density_zero (f : ℕ → ℝ)
    (hf : Tendsto (fun N : ℕ => f N / N) atTop (𝓝 0)) (c : ℕ) (hc : 1 ≤ c) :
    Tendsto (fun N : ℕ => f (c * N) / N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => c * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by simpa using Nat.mul_le_mul_right N hc) tendsto_id
  have h := (hf.comp ht).mul_const (c : ℝ)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  dsimp only [Function.comp_def]
  push_cast
  field_simp <;> ring

/-- The connector mass allowed by the proved primary-count estimate is o(N). -/
theorem connector_mass_density_zero :
    Tendsto (fun N : ℕ => ((2 * N : ℕ) : ℝ) ^ (9 / 10 : ℝ) *
      (⌈lambdaReal (2 * (N : ℝ))⌉₊ : ℝ) / N) atTop (𝓝 0) := by
  have h := (connector_ceiling_power_saving (by norm_num : (0 : ℝ) < 1 / 10)).const_mul
    ((2 : ℝ) ^ (9 / 10 : ℝ))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hid : (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) = N := by
    rw [← Real.rpow_add hn]
    norm_num
  have hne := (Real.rpow_pos_of_pos hn (1 / 10 : ℝ)).ne'
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le]
  calc
    (2 : ℝ) ^ (9 / 10 : ℝ) * ((⌈lambdaReal (2 * (N : ℝ))⌉₊ : ℝ) / (N : ℝ) ^ (1 / 10 : ℝ)) =
        ((2 : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) * (⌈lambdaReal (2 * (N : ℝ))⌉₊ : ℝ)) /
          ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by
      have h90 := (Real.rpow_pos_of_pos hn (9 / 10 : ℝ)).ne'
      field_simp [hne, h90] <;> ring
    _ = _ := by rw [hid]

/-- Conditional on the two analytic source estimates, all final deletion types
have zero normalized shell mass. No geometric or counting assumptions remain. -/
theorem finalDeletedShell_density_zero (n₀ : ℕ) (hP : LocalScales (manuscriptParameters n₀))
    (hcount : ∀ N : ℕ, (primaryCount (manuscriptParameters n₀) N : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ))
    (hJ : JiaBound (1 / 16 : ℝ)) (hcurve : CollisionCurveBound manuscriptTheta) :
    Tendsto (fun N : ℕ => ((finalDeletedShell (manuscriptParameters n₀) N).card : ℝ) / N) atTop (𝓝 0) := by
  have hlong := longInteriorShell_density_zero_of_jia
    (show 0 < manuscriptTheta by norm_num [manuscriptTheta])
    (show manuscriptTheta ≤ 1 / 8 by norm_num [manuscriptTheta])
    (jiaBound_mono (by norm_num [manuscriptTheta] : (1 / 16 : ℝ) ≤ manuscriptTheta) hJ)
  have hshort := (scaled_mass_density_zero (fun N => ellReal N * certificateMajorant N)
    (certificateMajorant_interior_mass_saving hcurve) 2 (by norm_num)).const_mul 2
  simp only [mul_zero] at hshort
  have hprefix : Tendsto (fun N : ℕ => (n₀ : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero := ((hprefix.add hlong).add hshort).add connector_mass_density_zero
  simp only [add_zero] at hzero
  have ht : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by change N ≤ 2 * N; omega) tendsto_id
  have hcover := ht.eventually (eventually_short_selections_majorant 1 (by norm_num) hJ)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hzero
  filter_upwards [hcover, eventually_ge_atTop 1] with N hcover hN
  have hseed : BufferedSeed (manuscriptParameters n₀) (2 * N) 1 := by
    intro Z _ _
    simpa only [one_mul] using hcount Z
  have hc := hcover n₀ hP hseed
  have hCnon : 0 ≤ certificateMajorant (2 * N) := (Nat.cast_nonneg _).trans hc
  have hn : (1 : ℝ) ≤ 2 * N := by exact_mod_cast (show 1 ≤ 2 * N by omega)
  have he1 : 1 ≤ ellReal (2 * (N : ℝ)) := by
    have hp := Real.one_le_rpow hn (show 0 ≤ manuscriptTheta by norm_num [manuscriptTheta])
    unfold ellReal
    linarith
  have heceil : (⌈ellReal (2 * (N : ℝ))⌉₊ : ℝ) ≤ 2 * ellReal (2 * (N : ℝ)) :=
    Nat.ceil_le_two_mul (by linarith)
  have hshortmass := mul_le_mul hc heceil (Nat.cast_nonneg _) hCnon
  have hconnectormass := mul_le_mul_of_nonneg_right (hcount (2 * N))
    (Nat.cast_nonneg ⌈lambdaReal (2 * (N : ℝ))⌉₊)
  have hfinite := finalDeletedShell_card n₀ N hP
  have hfinite' : ((finalDeletedShell (manuscriptParameters n₀) N).card : ℝ) ≤ (n₀ : ℝ) +
      ((longInteriorShell manuscriptTheta N).card : ℝ) +
      ((shortPrimaryEventsThrough (manuscriptParameters n₀) (2 * N)).card : ℝ) * (⌈ellReal (2 * (N : ℝ))⌉₊ : ℝ) +
      (primaryCount (manuscriptParameters n₀) (2 * N) : ℝ) * (⌈lambdaReal (2 * (N : ℝ))⌉₊ : ℝ) := by
    exact_mod_cast hfinite
  have hb : ((finalDeletedShell (manuscriptParameters n₀) N).card : ℝ) ≤ (n₀ : ℝ) +
      ((longInteriorShell manuscriptTheta N).card : ℝ) +
      2 * (ellReal (2 * N) * certificateMajorant (2 * N)) +
      ((2 * N : ℕ) : ℝ) ^ (9 / 10 : ℝ) * (⌈lambdaReal (2 * (N : ℝ))⌉₊ : ℝ) := by
    push_cast at hshortmass
    linarith
  have hd := div_le_div_of_nonneg_right hb (Nat.cast_nonneg N)
  simpa only [add_div, mul_div_assoc, Nat.cast_mul, Nat.cast_ofNat] using hd

theorem finalDeletedShell_counting_difference (P : SweepParameters) (N : ℕ) :
    ((finalDeletedShell P N).card : ℝ) =
      (countingFunction (sweepFinal P)ᶜ N : ℝ) - countingFunction (sweepFinal P)ᶜ (N / 2) := by
  classical
  let A := (Icc 1 (N / 2)).filter (fun n => n ∉ sweepFinal P)
  have heq : (Icc 1 N).filter (fun n => n ∉ sweepFinal P) = A ∪ finalDeletedShell P N := by
    ext n
    simp only [A, finalDeletedShell, mem_filter, mem_Icc, mem_Ioc, mem_union]
    have hhalf : N / 2 ≤ N := Nat.div_le_self N 2
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hn⟩
      by_cases hnh : n ≤ N / 2
      · exact Or.inl ⟨⟨hn1, hnh⟩, hn⟩
      · exact Or.inr ⟨⟨by omega, hnN⟩, hn⟩
    · rintro (⟨⟨hn1, hnh⟩, hn⟩ | ⟨⟨hhn, hnN⟩, hn⟩)
      · exact ⟨⟨hn1, hnh.trans hhalf⟩, hn⟩
      · exact ⟨⟨by omega, hnN⟩, hn⟩
  have hdisj : Disjoint A (finalDeletedShell P N) := by
    apply disjoint_left.mpr
    intro n ha hb
    have hlo := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have hhi := (mem_Icc.mp (mem_filter.mp ha).1).2
    omega
  have hcard := congrArg Finset.card heq
  rw [card_union_of_disjoint hdisj] at hcard
  have hc : countingFunction (sweepFinal P)ᶜ N =
      countingFunction (sweepFinal P)ᶜ (N / 2) + (finalDeletedShell P N).card := by
    simpa only [countingFunction, Set.mem_compl_iff, A] using hcard
  have hc' : (countingFunction (sweepFinal P)ᶜ N : ℝ) =
      (countingFunction (sweepFinal P)ᶜ (N / 2) : ℝ) + ((finalDeletedShell P N).card : ℝ) := by exact_mod_cast hc
  linarith

theorem densityOne_of_finalDeletedShell (P : SweepParameters)
    (hzero : Tendsto (fun N : ℕ => ((finalDeletedShell P N).card : ℝ) / N) atTop (𝓝 0)) :
    DensityOne (sweepFinal P) := by
  apply densityOne_of_deleted_shells
  have ht : Tendsto (fun k : ℕ => 2 ^ (k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ k))) tendsto_id
  have h := hzero.comp ht
  convert h using 1
  ext k
  dsimp only [Function.comp_def]
  rw [finalDeletedShell_counting_difference]
  simp [pow_succ]

/-- The complete manuscript construction and density conclusion, conditional
only on the explicitly stated Jia and collision-curve analytic estimates. -/
theorem manuscriptDensity_of_analytic_inputs (hJ : JiaBound (1 / 16 : ℝ))
    (hcurve : CollisionCurveBound manuscriptTheta) : ManuscriptDensity := by
  filter_upwards [eventually_manuscript_primary_bound hJ hcurve] with n₀ hN
  intro hp
  obtain ⟨hP, hcount⟩ := hN hp
  exact densityOne_of_finalDeletedShell (manuscriptParameters n₀)
    (finalDeletedShell_density_zero n₀ hP hcount hJ hcurve)

/-- The Erdős 421 conclusion, with its remaining analytic dependencies visible. -/
theorem main_of_analytic_inputs (hJ : JiaBound (1 / 16 : ℝ))
    (hcurve : CollisionCurveBound manuscriptTheta) : MainStatement :=
  main_of_manuscript_density (manuscriptDensity_of_analytic_inputs hJ hcurve)

end Erdos421
