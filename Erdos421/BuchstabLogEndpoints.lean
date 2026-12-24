module

public import Erdos421.BuchstabIntegralEstimates


@[expose] public section

namespace Erdos421
noncomputable section
open Set

theorem log_two_lower : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by
  have h : (693147 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 := by
    apply log_series_enclosure 2 _ _ 24
    all_goals norm_num [Finset.sum_range_succ]
  exact h.1

theorem log_fortyseven_thirtytwo_bounds :
    (961 / 2500 : ℝ) ≤ Real.log (47 / 32) ∧ Real.log (47 / 32) ≤ 96103 / 250000 := by
  apply log_series_enclosure (47 / 32) _ _ 20
  all_goals norm_num [Finset.sum_range_succ]

theorem log_seventeen_ten_lower : (2653 / 5000 : ℝ) ≤ Real.log (17 / 10) := by
  have h : (2653 / 5000 : ℝ) ≤ Real.log (17 / 10) ∧ Real.log (17 / 10) ≤ 531 / 1000 := by
    apply log_series_enclosure (17 / 10) _ _ 20
    all_goals norm_num [Finset.sum_range_succ]
  exact h.1

theorem log_thirtyseven_twenty_lower : (6151 / 10000 : ℝ) ≤ Real.log (37 / 20) := by
  have h : (6151 / 10000 : ℝ) ≤ Real.log (37 / 20) ∧ Real.log (37 / 20) ≤ 616 / 1000 := by
    apply log_series_enclosure (37 / 20) _ _ 20
    all_goals norm_num [Finset.sum_range_succ]
  exact h.1

theorem log_eleven_eighths_upper : Real.log (11 / 8) ≤ 15923 / 50000 := by
  have h : (3184 / 10000 : ℝ) ≤ Real.log (11 / 8) ∧ Real.log (11 / 8) ≤ 15923 / 50000 := by
    apply log_series_enclosure (11 / 8) _ _ 16
    all_goals norm_num [Finset.sum_range_succ]
  exact h.2

theorem log_lower_segment (a b x : ℝ) (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.log a + (x - a) / b ≤ Real.log x := by
  have hx : 0 < x := ha.trans_le hax
  have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr hax) hx hxb
  have he : (x - a) / x = 1 - a / x := by field_simp
  rw [he] at hd
  have h := log_lower_tangent a x ha hx
  linarith

theorem buchstab_two_anchor_upper (u : ℝ) (hlo : 2 ≤ u) (hhi : u ≤ 79 / 32) :
    buchstab u ≤ 701 / 1250 := by
  rw [buchstab_two_three u hlo (by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  have h := log_tangent_bound (47 / 32) (u - 1) (by norm_num) (by linarith)
  have hb := log_fortyseven_thirtytwo_bounds.2
  norm_num at h
  linarith

theorem buchstab_two_nineteen_eighths_upper (u : ℝ) (hlo : 2 ≤ u) (hhi : u ≤ 19 / 8) :
    buchstab u ≤ 347 / 625 := by
  rw [buchstab_two_three u hlo (by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  have h := log_tangent_bound (11 / 8) (u - 1) (by norm_num) (by linarith)
  have hb := log_eleven_eighths_upper
  norm_num at h
  linarith

theorem buchstab_anchor_three_lower (u : ℝ) (hlo : 79 / 32 ≤ u) (hhi : u ≤ 3) :
    5607 / 10000 ≤ buchstab u := by
  rw [buchstab_two_three u (by linarith) hhi]
  apply (le_div_iff₀ (by linarith : 0 < u)).mpr
  by_cases h : u ≤ 27 / 10
  · have hh := log_lower_segment (47 / 32) (17 / 10) (u - 1) (by norm_num)
      (by linarith) (by linarith)
    have hb := log_fortyseven_thirtytwo_bounds.1
    norm_num at hh
    linarith
  · by_cases h' : u ≤ 57 / 20
    · have hh := log_lower_segment (17 / 10) (37 / 20) (u - 1) (by norm_num)
        (by linarith) (by linarith)
      have hb := log_seventeen_ten_lower
      norm_num at hh
      linarith
    · have hh := log_lower_segment (37 / 20) 2 (u - 1) (by norm_num)
        (by linarith) (by linarith)
      have hb := log_thirtyseven_twenty_lower
      norm_num at hh
      linarith

theorem buchstab_five_halves_three_lower (u : ℝ) (hlo : 5 / 2 ≤ u) (hhi : u ≤ 3) :
    5617 / 10000 ≤ buchstab u := by
  rw [buchstab_two_three u (by linarith) hhi]
  apply (le_div_iff₀ (by linarith : 0 < u)).mpr
  by_cases h : u ≤ 27 / 10
  · have hh := log_lower_segment (3 / 2) (17 / 10) (u - 1) (by norm_num)
      (by linarith) (by linarith)
    have hb : (4054 / 10000 : ℝ) ≤ Real.log (3 / 2) := by
      have hlog : (4054 / 10000 : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ 811 / 2000 := by
        apply log_series_enclosure (3 / 2) _ _ 16
        all_goals norm_num [Finset.sum_range_succ]
      exact hlog.1
    norm_num at hh
    linarith
  · by_cases h' : u ≤ 57 / 20
    · have hh := log_lower_segment (17 / 10) (37 / 20) (u - 1) (by norm_num)
        (by linarith) (by linarith)
      have hb := log_seventeen_ten_lower
      norm_num at hh
      linarith
    · have hh := log_lower_segment (37 / 20) 2 (u - 1) (by norm_num)
        (by linarith) (by linarith)
      have hb := log_thirtyseven_twenty_lower
      norm_num at hh
      linarith

end
end Erdos421
