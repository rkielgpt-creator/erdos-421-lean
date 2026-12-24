module

public import Erdos421.BuchstabFirstNumerics


@[expose] public section

/-! Jia Lemma 20(ii): the uniform bound ω(u) ≤ 0.5644 for u ≥ 3.
This proof uses certified logarithm bounds and elementary integration,
with no assumed numerical table. -/

namespace Erdos421
noncomputable section
open Set MeasureTheory

theorem buchstab_window_upper (a u b c : ℝ) (ha : 1 ≤ a) (hu : a + 1 ≤ u)
    (hbase : buchstab (a + 1) ≤ b)
    (hforcing : ∀ t ∈ Icc a (u - 1), buchstab t ≤ c) :
    u * buchstab u ≤ (a + 1) * b + (u - 1 - a) * c := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ u - 1 by linarith)
    (continuous_buchstab.intervalIntegrable a (u - 1)) intervalIntegrable_const hforcing
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [buchstab_window_integral a u ha hu]
  exact add_le_add (mul_le_mul_of_nonneg_left hbase (by linarith)) h

theorem buchstab_three_seven_halves_upper (u : ℝ) (hlo : 3 ≤ u) (hhi : u ≤ 7 / 2) :
    buchstab u ≤ 1411 / 2500 := by
  have h := buchstab_window_upper 2 u (112877 / 200000) (2811 / 5000) (by norm_num)
    (by linarith) (by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using buchstab_three_upper) (fun t ht =>
      buchstab_two_five_halves_upper t ht.1 (by linarith [ht.2]))
  norm_num at h
  nlinarith

theorem buchstab_seven_halves_upper : buchstab (7 / 2) ≤ 1407 / 2500 := by
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (2 : ℝ) ≤ 9 / 4)
    (continuous_buchstab.intervalIntegrable (2 : ℝ) (9 / 4)) intervalIntegrable_const
    (fun t ht => buchstab_two_nine_quarters_upper t ht.1 ht.2)
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (9 / 4 : ℝ) ≤ 5 / 2)
    (continuous_buchstab.intervalIntegrable (9 / 4 : ℝ) (5 / 2)) intervalIntegrable_const
    (fun t ht => buchstab_two_five_halves_upper t (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (continuous_buchstab.intervalIntegrable (μ := volume) (2 : ℝ) (9 / 4))
    (continuous_buchstab.intervalIntegrable (μ := volume) (9 / 4 : ℝ) (5 / 2))
  have hw := buchstab_window_integral 2 (7 / 2) (by norm_num) (by norm_num)
  norm_num at hw
  have hb := buchstab_three_upper
  linarith

theorem buchstab_seven_halves_four_upper (u : ℝ) (hlo : 7 / 2 ≤ u) (hhi : u ≤ 4) :
    buchstab u ≤ 1411 / 2500 := by
  have h := buchstab_window_upper (5 / 2) u (1407 / 2500) (709 / 1250) (by norm_num)
    (by linarith) (by convert buchstab_seven_halves_upper using 1; norm_num)
    (fun t ht => buchstab_upper_05672 t (by linarith [ht.1]))
  norm_num at h
  nlinarith

theorem buchstab_three_four_upper (u : ℝ) (hlo : 3 ≤ u) (hhi : u ≤ 4) :
    buchstab u ≤ 1411 / 2500 := by
  by_cases h : u ≤ 7 / 2
  · exact buchstab_three_seven_halves_upper u hlo h
  · exact buchstab_seven_halves_four_upper u (le_of_not_ge h) hhi

theorem buchstab_jia_lemma20_ii (u : ℝ) (hu : 3 ≤ u) : buchstab u ≤ 1411 / 2500 := by
  have h := buchstab_bounds_propagate 3 (1 / 2) (1411 / 2500) (by norm_num)
    (fun t ht => ⟨(buchstab_bounds t (by linarith [ht.1])).1,
      buchstab_three_four_upper t ht.1 (by linarith [ht.2])⟩) u hu
  exact h.2

theorem buchstab_deriv_le_00224 (u : ℝ) (hu : 3 ≤ u) :
    |deriv buchstab u| ≤ 14 / 625 := by
  apply (buchstab_deriv_bound u (1 / 2) (709 / 1250) (by linarith)
    ⟨(buchstab_bounds u (by linarith)).1, buchstab_upper_05672 u (by linarith)⟩
    ⟨(buchstab_bounds (u - 1) (by linarith)).1,
      buchstab_upper_05672 (u - 1) (by linarith)⟩).trans
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  linarith

end
end Erdos421
