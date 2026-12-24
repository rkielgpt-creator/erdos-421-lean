module

public import Erdos421.Scales
public import Mathlib.Analysis.SpecialFunctions.Log.Base


@[expose] public section

namespace Erdos421
open Filter Topology

theorem log_pow_div_rpow_tendsto_zero (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ s) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero

theorem power_log_ratio_tendsto_zero (k : ℕ) {a b : ℝ} (hab : a < b) :
    Tendsto (fun x : ℝ => x ^ a * (Real.log x) ^ k / x ^ b) atTop (𝓝 0) := by
  apply (log_pow_div_rpow_tendsto_zero k (sub_pos.mpr hab)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show b = a + (b - a) by ring, Real.rpow_add hx]
  have ha := (Real.rpow_pos_of_pos hx a).ne'
  field_simp <;> ring

theorem lambdaReal_div_rpow_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => lambdaReal x / x ^ s) atTop (𝓝 0) := by
  convert (log_pow_div_rpow_tendsto_zero 2 hs).const_mul (4000 / Real.log 2) using 1
  · ext x
    unfold lambdaReal
    ring
  · simp

theorem lambdaReal_double_div_rpow_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => lambdaReal (2 * x) / x ^ s) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_id
  have h := ((lambdaReal_div_rpow_tendsto_zero hs).comp ht).const_mul ((2 : ℝ) ^ s)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
  have htwo := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s).ne'
  field_simp <;> ring

theorem ellReal_double_le {x : ℝ} (hx : 0 ≤ x) : ellReal (2 * x) ≤ 2 * ellReal x := by
  have htwo : (2 : ℝ) ^ manuscriptTheta ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [manuscriptTheta] : manuscriptTheta ≤ 1)
  unfold ellReal
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx]
  nlinarith [Real.rpow_nonneg hx manuscriptTheta]

noncomputable def manuscriptBuffer (Y : ℕ) : ℕ :=
  ⌈(Y : ℝ) + ellReal (2 * Y) + lambdaReal (2 * Y)⌉₊

theorem manuscriptBuffer_lower (Y : ℕ) :
    (Y : ℝ) + ellReal (2 * Y) + lambdaReal (2 * Y) ≤ manuscriptBuffer Y := Nat.le_ceil _

theorem eventually_manuscriptBuffer_bounds :
    ∀ᶠ Y : ℕ in atTop,
      Y ≤ manuscriptBuffer Y ∧
      (manuscriptBuffer Y : ℝ) ≤ (Y : ℝ) + 100 * ellReal Y ∧
      manuscriptBuffer Y ≤ 2 * Y := by
  have hl := (lambdaReal_double_div_rpow_tendsto_zero
    (show 0 < manuscriptTheta by norm_num [manuscriptTheta])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := rpowTheta_div_tendsto_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 8,
    hl.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    he.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with Y hY hl he
  have hy : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hp1 : (1 : ℝ) ≤ (Y : ℝ) ^ manuscriptTheta :=
    Real.one_le_rpow hy1 (by norm_num [manuscriptTheta])
  have hl' := (div_lt_iff₀ (Real.rpow_pos_of_pos hy manuscriptTheta)).mp hl
  have he' := (div_lt_iff₀ hy).mp he
  have hdouble := ellReal_double_le hy.le
  have hupper : (manuscriptBuffer Y : ℝ) ≤ (Y : ℝ) + ellReal (2 * Y) + lambdaReal (2 * Y) + 1 := by
    exact (Nat.cast_le.mpr (Nat.ceil_le_floor_add_one _)).trans
      (by
        push_cast
        have he : 0 ≤ ellReal (2 * (Y : ℝ)) := by unfold ellReal; positivity
        have hla := lambdaReal_nonneg (2 * (Y : ℝ))
        have hpos : 0 ≤ (Y : ℝ) + ellReal (2 * Y) + lambdaReal (2 * Y) := by linarith
        linarith [Nat.floor_le hpos])
  have hlower := manuscriptBuffer_lower Y
  have hel : 0 ≤ ellReal (2 * (Y : ℝ)) := by unfold ellReal; positivity
  have hla := lambdaReal_nonneg (2 * Y)
  have hYB : Y ≤ manuscriptBuffer Y := Nat.cast_le.mp (by linarith : (Y : ℝ) ≤ manuscriptBuffer Y)
  refine ⟨hYB, ?_, ?_⟩
  · unfold ellReal at *
    linarith
  · have hY8 : (8 : ℝ) ≤ Y := by exact_mod_cast hY
    have hB2 : (manuscriptBuffer Y : ℝ) ≤ 2 * Y := by
      unfold ellReal at *
      linarith
    exact_mod_cast hB2

theorem connector_ceiling_power_saving {s : ℝ} (hs : 0 < s) :
    Tendsto (fun Y : ℕ => (⌈lambdaReal (2 * (Y : ℝ))⌉₊ : ℝ) / (Y : ℝ) ^ s) atTop (𝓝 0) := by
  have hl := (lambdaReal_double_div_rpow_tendsto_zero hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := (log_pow_div_rpow_tendsto_zero 0 hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [pow_zero] at h1
  have hlim := hl.add h1
  simp only [add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun Y => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop 1] with Y hY
  have hceil : (⌈lambdaReal (2 * (Y : ℝ))⌉₊ : ℝ) ≤ lambdaReal (2 * Y) + 1 := by
    exact (Nat.cast_le.mpr (Nat.ceil_le_floor_add_one _)).trans
      (by push_cast; linarith [Nat.floor_le (lambdaReal_nonneg (2 * (Y : ℝ)))])
  simpa only [add_div, Function.comp_apply] using div_le_div_of_nonneg_right hceil (Real.rpow_nonneg (Nat.cast_nonneg Y) s)

theorem natLog_le_realLog (N : ℕ) : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
  simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb N 2

end Erdos421
