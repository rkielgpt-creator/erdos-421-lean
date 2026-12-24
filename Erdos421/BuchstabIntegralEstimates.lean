module

public import Erdos421.BuchstabUpperBound


@[expose] public section

/-! Explicit lower and upper integrals on each subinterval of [2,3].
The formulas use elementary lower and upper bounds for the logarithm. -/

namespace Erdos421
noncomputable section
open Set MeasureTheory Finset

theorem log_series_enclosure (q l u : ℝ) (n : ℕ)
    (hx₀ : 0 ≤ 1 - q⁻¹) (hx₁ : 1 - q⁻¹ < 1)
    (hl : l ≤ (∑ i ∈ range n, (1 - q⁻¹) ^ (i + 1) / (i + 1)) -
      (1 - q⁻¹) ^ (n + 1) / q⁻¹)
    (hu : (∑ i ∈ range n, (1 - q⁻¹) ^ (i + 1) / (i + 1)) +
      (1 - q⁻¹) ^ (n + 1) / q⁻¹ ≤ u) : l ≤ Real.log q ∧ Real.log q ≤ u := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := 1 - q⁻¹) (by rwa [abs_of_nonneg hx₀]) n
  rw [abs_of_nonneg hx₀, sub_sub_cancel, Real.log_inv] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

theorem log_lower_tangent (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Real.log a + 1 - a / x ≤ Real.log x := by
  have h := log_tangent_bound x a hx ha
  linarith

theorem buchstab_integral_bounds (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    (a + 1 + Real.log (a - 1)) * Real.log (b / a) -
        (a - 1) * Real.log ((b - 1) / (a - 1)) ≤ ∫ t in a..b, buchstab t ∧
      (∫ t in a..b, buchstab t) ≤
        (Real.log (a - 1) - 1 / (a - 1)) * Real.log (b / a) + (b - a) / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro t ht
    rw [uIcc_of_le hab] at ht
    change t ≠ 0
    linarith [ht.1]
  have hi' : IntervalIntegrable (fun t : ℝ => 1 / (t - 1)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hab] at ht
    change t - 1 ≠ 0
    linarith [ht.1]
  have hlintegrable := (hi.const_mul (a + 1 + Real.log (a - 1))).sub (hi'.const_mul (a - 1))
  have huintegrable := (hi.const_mul (Real.log (a - 1) - 1 / (a - 1))).add
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 1 / (a - 1)) volume a b)
  have hlow := intervalIntegral.integral_mono_on hab hlintegrable
    (continuous_buchstab.intervalIntegrable a b) (fun t ht => by
      rw [buchstab_two_three t (ha.trans ht.1) (ht.2.trans hb)]
      have h := log_lower_tangent (a - 1) (t - 1) ha1 (by linarith [ht.1])
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : 0 < t - 1 := by linarith [ht.1]
      convert div_le_div_of_nonneg_right (add_le_add_left h 1) ht0.le using 1
      all_goals (field_simp [ht0.ne', ha1.ne']; ring))
  have hupp := intervalIntegral.integral_mono_on hab
    (continuous_buchstab.intervalIntegrable a b) huintegrable (fun t ht => by
      rw [buchstab_two_three t (ha.trans ht.1) (ht.2.trans hb)]
      have h := log_tangent_bound (a - 1) (t - 1) ha1 (by linarith [ht.1])
      have ht0 : 0 < t := by linarith [ht.1]
      convert div_le_div_of_nonneg_right (add_le_add_left h 1) ht0.le using 1
      all_goals (field_simp [ht0.ne', ha1.ne']; ring))
  have heq : (∫ t in a..b, 1 / (t - 1)) = Real.log ((b - 1) / (a - 1)) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => 1 / t) 1,
      integral_one_div_of_pos ha1 hb1]
  simp only [intervalIntegral.integral_sub (hi.const_mul _) (hi'.const_mul _),
    intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_one_div_of_pos ha0 hb0,
    intervalIntegral.integral_const, smul_eq_mul, heq] at hlow hupp
  exact ⟨hlow, by convert hupp using 1; ring⟩

theorem buchstab_integral_enclosure (a b l u al au rl ru sl su : ℝ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hal : 0 ≤ al) (hrl : 0 ≤ rl)
    (hA : al ≤ Real.log (a - 1) ∧ Real.log (a - 1) ≤ au)
    (hR : rl ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ ru)
    (hS : sl ≤ Real.log ((b - 1) / (a - 1)) ∧ Real.log ((b - 1) / (a - 1)) ≤ su)
    (hl : l ≤ (a + 1 + al) * rl - (a - 1) * su)
    (hu : au * ru - (1 / (a - 1)) * rl + (b - a) / (a - 1) ≤ u) :
    l ≤ (∫ t in a..b, buchstab t) ∧ (∫ t in a..b, buchstab t) ≤ u := by
  have hbase := buchstab_integral_bounds a b ha hab hb
  have hlogA : 0 ≤ Real.log (a - 1) := hal.trans hA.1
  have hlogR : 0 ≤ Real.log (b / a) := hrl.trans hR.1
  have hp₁ := mul_le_mul (add_le_add_left hA.1 (a + 1)) hR.1 hrl
    (show 0 ≤ Real.log (a - 1) + (a + 1) by linarith)
  have hp₂ := mul_le_mul_of_nonneg_left hS.2 (show 0 ≤ a - 1 by linarith)
  have hp₃ := mul_le_mul hA.2 hR.2 hlogR (hlogA.trans hA.2)
  have hp₄ := mul_le_mul_of_nonneg_left hR.1
    (show 0 ≤ 1 / (a - 1) from div_nonneg zero_le_one (by linarith))
  constructor <;> nlinarith [hbase.1, hbase.2]

end
end Erdos421
