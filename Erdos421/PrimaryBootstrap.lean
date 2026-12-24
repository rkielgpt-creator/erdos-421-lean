module

public import Erdos421.CertificateMajorant


@[expose] public section

namespace Erdos421
open Filter Topology

theorem eventually_seed_buffer_below_scale :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) / 2 + 200 * ellReal N < N := by
  have h := rpowTheta_div_tendsto_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 800))] with N hN hsmall
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmul := (div_lt_iff₀ hn).mp hsmall
  unfold ellReal
  linarith

/-- Strong induction closes the paper's buffered seed for every integer scale.
Both analytic inputs remain explicit hypotheses of this theorem. -/
theorem eventually_primaryCount_bound (hJ : JiaBound (1 / 16 : ℝ))
    (hcurve : CollisionCurveBound manuscriptTheta) :
    ∀ᶠ n₀ : ℕ in atTop, LocalScales (manuscriptParameters n₀) →
      ∀ N : ℕ, (primaryCount (manuscriptParameters n₀) N : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
  let δ : ℝ := 1 - (1 / 2 : ℝ) ^ (9 / 10 : ℝ)
  have hδ : 0 < δ := by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 9 / 10)
    exact sub_pos.mpr h
  have hsmall := (primaryShellMajorant_power_saving hcurve).eventually (eventually_lt_nhds hδ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_primary_shell_majorant 1 (by norm_num) hJ).and
      (eventually_seed_buffer_below_scale.and (hsmall.and (eventually_ge_atTop 1))))
  filter_upwards [eventually_ge_atTop N₀] with n₀ hn₀
  intro hP N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hNstart : N < n₀
    · rw [primaryCount_below_start (manuscriptParameters n₀) hP.start_three hNstart, Nat.cast_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg N) _
    · have hN₀' : N₀ ≤ N := by omega
      obtain ⟨hshell, hbuffer, hsmall, hN1⟩ := hN₀ N hN₀'
      have hseed : BufferedSeed (manuscriptParameters n₀) N 1 := by
        intro Z _ hZ
        have hZN : Z < N := Nat.cast_lt.mp (hZ.trans_lt hbuffer)
        simpa only [one_mul] using ih Z hZN
      have hcount := hshell n₀ hP hseed
      have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hp := Real.rpow_pos_of_pos hn (9 / 10 : ℝ)
      have hbudget := (div_lt_iff₀ hp).mp hsmall
      have hhalf : N / 2 < N := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (N / 2) hhalf
      have hmono := primaryCount_mono (manuscriptParameters n₀) hP.start_three (Nat.div_le_self N 2)
      rw [Nat.cast_sub hmono] at hcount
      have hhalfReal : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) * (1 / 2 : ℝ) := by
        have hh : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
        have hh' : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hh
        linarith
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (N / 2)) hhalfReal
        (by norm_num : (0 : ℝ) ≤ 9 / 10)
      rw [Real.mul_rpow hn.le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpow
      dsimp only [δ] at hbudget
      nlinarith

/-- Concrete scales and the primary-count bound hold simultaneously beyond one
uniform initial cutoff. -/
theorem eventually_manuscript_primary_bound (hJ : JiaBound (1 / 16 : ℝ))
    (hcurve : CollisionCurveBound manuscriptTheta) :
    ∀ᶠ n₀ : ℕ in atTop, n₀.Prime →
      LocalScales (manuscriptParameters n₀) ∧
      ∀ N : ℕ, (primaryCount (manuscriptParameters n₀) N : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
  obtain ⟨S, _, hscale⟩ := eventually_manuscript_localScales
  filter_upwards [eventually_ge_atTop S, eventually_primaryCount_bound hJ hcurve]
    with n₀ hn₀ hbound
  intro hp
  have hP := hscale n₀ hn₀ hp
  exact ⟨hP, hbound hP⟩

end Erdos421
