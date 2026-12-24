module

public import Erdos421.LongGapEstimates


@[expose] public section

namespace Erdos421
open Finset Filter Topology

def LongShellFamily (θ : ℝ) (S : ℕ → Finset PrimeGap) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ G ∈ S N,
    N ≤ 4 * G.left ∧ G.left ≤ N ∧ 2 * (G.left : ℝ) ^ θ ≤ G.width

theorem exceptionalCount_le (θ : ℝ) (N : ℕ) : exceptionalCount θ N ≤ N := by
  classical
  have h := card_filter_le (s := Icc 1 N) (p := Exceptional θ)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, exceptionalCount, exceptionalNumbers] using h

/-- The normalized exceptional count tends to zero, conditional on the stated
Jia input. This theorem does not supply a proof of that input. -/
theorem exceptional_density_zero_of_jia {θ : ℝ} (hJ : JiaBound θ) :
    Tendsto (fun N : ℕ => (exceptionalCount θ N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨B, C, hB, _, N₀, _, hbound⟩ := hJ
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => C * (Real.log N) ^ (-B)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (show 0 < B by linarith)).comp hlog).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ hzero
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_iff₀ hNpos).mpr
  have := hbound N hN₀
  nlinarith

theorem exceptional_scaled_density_zero_of_jia {θ : ℝ} (hJ : JiaBound θ)
    (c : ℕ) (hc : 1 ≤ c) :
    Tendsto (fun N : ℕ => (exceptionalCount θ (c * N) : ℝ) / N) atTop (𝓝 0) := by
  have hmul : Tendsto (fun N : ℕ => c * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by simpa using Nat.mul_le_mul_right N hc) tendsto_id
  have h := ((exceptional_density_zero_of_jia hJ).comp hmul).mul_const (c : ℝ)
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  convert h using 1
  · ext N
    by_cases hN : N = 0
    · subst N; simp
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      simp only [Function.comp_apply, Nat.cast_mul]
      field_simp <;> ring
  · simp

theorem eventually_large_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, 8 ≤ (N : ℝ) ^ θ :=
  ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8

theorem long_gap_mass_density_zero_of_jia {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    {S : ℕ → Finset PrimeGap} (hS : LongShellFamily θ S) (hJ : JiaBound θ) :
    Tendsto (fun N : ℕ => (gapMass (S N) N : ℝ) / N) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ => (exceptionalCount θ N : ℝ) / N +
      16 * ((exceptionalCount θ (3 * N) : ℝ) / N)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (exceptional_density_zero_of_jia hJ).add
      ((exceptional_scaled_density_zero_of_jia hJ 3 (by norm_num)).const_mul 16)
  apply squeeze_zero' (Eventually.of_forall (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ hzero
  filter_upwards [eventually_ge_atTop 1, eventually_large_rpow hθ0] with N hN hlarge
  have hb := long_gap_mass_from_exceptional hθ0.le hθ (S N) hN hlarge
    (fun G hG => (hS N hN G hG).1) (fun G hG => (hS N hN G hG).2.1)
    (fun G hG => (hS N hN G hG).2.2)
  have hb' : (gapMass (S N) N : ℝ) ≤ (exceptionalCount θ N : ℝ) +
      16 * exceptionalCount θ (3 * N) := by exact_mod_cast hb
  have hd := div_le_div_of_nonneg_right hb' (Nat.cast_nonneg N)
  simpa only [add_div, mul_div_assoc] using hd

/-- The count estimate needed by the bootstrap already follows with a power
saving from the trivial exceptional-count bound; Jia is needed for the mass. -/
theorem long_gap_count_power_saving {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hα : 1 - θ < α) {S : ℕ → Finset PrimeGap} (hS : LongShellFamily θ S) :
    Tendsto (fun N : ℕ => ((S N).card : ℝ) / (N : ℝ) ^ α) atTop (𝓝 0) := by
  have hz : Tendsto (fun N : ℕ => 24 * (N : ℝ) ^ (1 - θ - α)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < θ + α - 1 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [show -(θ + α - 1) = 1 - θ - α by ring, mul_zero, Function.comp_apply] using h.const_mul 24
  apply squeeze_zero' (Eventually.of_forall (fun N => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) _ hz
  filter_upwards [eventually_ge_atTop 1, eventually_large_rpow hθ0] with N hN hlarge
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := long_gap_count_scaled hθ0.le hθ (S N) hN hlarge
    (fun G hG => (hS N hN G hG).1) (fun G hG => (hS N hN G hG).2.1)
    (fun G hG => (hS N hN G hG).2.2)
  have he : (exceptionalCount θ (3 * N) : ℝ) ≤ 3 * (N : ℝ) :=
    by exact_mod_cast exceptionalCount_le θ (3 * N)
  have hb' : ((S N).card : ℝ) * (N : ℝ) ^ θ ≤ 24 * (N : ℝ) := by linarith
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hNpos α)).mpr
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hNpos θ)).mp
  have hid : (24 * (N : ℝ) ^ (1 - θ - α) * (N : ℝ) ^ α) * (N : ℝ) ^ θ = 24 * N := by
    calc
      _ = 24 * ((N : ℝ) ^ (1 - θ - α) * (N : ℝ) ^ α * (N : ℝ) ^ θ) := by ring
      _ = 24 * N := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
          show 1 - θ - α + α + θ = 1 by ring, Real.rpow_one]
  simpa only [mul_comm ((N : ℝ) ^ θ)] using hb'.trans_eq hid.symm

end Erdos421
