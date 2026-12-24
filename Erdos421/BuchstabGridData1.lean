module

public import Erdos421.BuchstabIntegralEstimates


@[expose] public section

/-! Rational certificates for eight explicit Buchstab integration cells.
The numerical conditions are checked by Lean kernel proof terms. -/

namespace Erdos421
noncomputable section
open MeasureTheory
set_option maxHeartbeats 2000000

theorem buchstab_grid_8_qa : ((2231435513 / 10000000000) : ℝ) ≤ Real.log (5 / 4) ∧
    Real.log (5 / 4) ≤ (1115717757 / 5000000000) := by
  apply log_series_enclosure (5 / 4) (2231435513 / 10000000000) (1115717757 / 5000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_8_qr : ((137933221 / 10000000000) : ℝ) ≤ Real.log (73 / 72) ∧
    Real.log (73 / 72) ≤ (68966611 / 5000000000) := by
  apply log_series_enclosure (73 / 72) (137933221 / 10000000000) (68966611 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_8_qs : ((1975409 / 80000000) : ℝ) ≤ Real.log (41 / 40) ∧
    Real.log (41 / 40) ≤ (123463063 / 5000000000) := by
  apply log_series_enclosure (41 / 40) (1975409 / 80000000) (123463063 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_8_integral : ((266256593 / 15625000000) : ℝ) ≤
    (∫ t in ((9 / 4) : ℝ)..(73 / 32), buchstab t) ∧
    (∫ t in ((9 / 4) : ℝ)..(73 / 32), buchstab t) ≤ (8521616611 / 500000000000) := by
  apply buchstab_integral_enclosure (9 / 4) (73 / 32) (266256593 / 15625000000) (8521616611 / 500000000000) (2231435513 / 10000000000) (1115717757 / 5000000000) (137933221 / 10000000000) (68966611 / 5000000000) (1975409 / 80000000) (123463063 / 5000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((9 / 4) : ℝ) - 1 = (5 / 4) by norm_num] using buchstab_grid_8_qa
  · simpa only [show ((73 / 32) : ℝ) / (9 / 4) = (73 / 72) by norm_num] using buchstab_grid_8_qr
  · simpa only [show (((73 / 32) : ℝ) - 1) / ((9 / 4) - 1) = (41 / 40) by norm_num] using buchstab_grid_8_qs
  · norm_num
  · norm_num

theorem buchstab_grid_9_qa : ((2478361639 / 10000000000) : ℝ) ≤ Real.log (41 / 32) ∧
    Real.log (41 / 32) ≤ (61959041 / 250000000) := by
  apply log_series_enclosure (41 / 32) (2478361639 / 10000000000) (61959041 / 250000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_9_qr : ((3401413 / 250000000) : ℝ) ≤ Real.log (74 / 73) ∧
    Real.log (74 / 73) ≤ (136056521 / 10000000000) := by
  apply log_series_enclosure (74 / 73) (3401413 / 250000000) (136056521 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_9_qs : ((48195103 / 2000000000) : ℝ) ≤ Real.log (42 / 41) ∧
    Real.log (42 / 41) ≤ (60243879 / 2500000000) := by
  apply log_series_enclosure (42 / 41) (48195103 / 2000000000) (60243879 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_9_integral : ((4285132559 / 250000000000) : ℝ) ≤
    (∫ t in ((73 / 32) : ℝ)..(37 / 16), buchstab t) ∧
    (∫ t in ((73 / 32) : ℝ)..(37 / 16), buchstab t) ≤ (3428634213 / 200000000000) := by
  apply buchstab_integral_enclosure (73 / 32) (37 / 16) (4285132559 / 250000000000) (3428634213 / 200000000000) (2478361639 / 10000000000) (61959041 / 250000000) (3401413 / 250000000) (136056521 / 10000000000) (48195103 / 2000000000) (60243879 / 2500000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((73 / 32) : ℝ) - 1 = (41 / 32) by norm_num] using buchstab_grid_9_qa
  · simpa only [show ((37 / 16) : ℝ) / (73 / 32) = (74 / 73) by norm_num] using buchstab_grid_9_qr
  · simpa only [show (((37 / 16) : ℝ) - 1) / ((73 / 32) - 1) = (42 / 41) by norm_num] using buchstab_grid_9_qs
  · norm_num
  · norm_num

theorem buchstab_grid_10_qa : ((1359668577 / 5000000000) : ℝ) ≤ Real.log (21 / 16) ∧
    Real.log (21 / 16) ≤ (543867431 / 2000000000) := by
  apply log_series_enclosure (21 / 16) (1359668577 / 5000000000) (543867431 / 2000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_10_qr : ((134230203 / 10000000000) : ℝ) ≤ Real.log (75 / 74) ∧
    Real.log (75 / 74) ≤ (33557551 / 2500000000) := by
  apply log_series_enclosure (75 / 74) (134230203 / 10000000000) (33557551 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_10_qs : ((117652487 / 5000000000) : ℝ) ≤ Real.log (43 / 42) ∧
    Real.log (43 / 42) ≤ (9412199 / 400000000) := by
  apply log_series_enclosure (43 / 42) (117652487 / 5000000000) (9412199 / 400000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_10_integral : ((17230148557 / 1000000000000) : ℝ) ≤
    (∫ t in ((37 / 16) : ℝ)..(75 / 32), buchstab t) ∧
    (∫ t in ((37 / 16) : ℝ)..(75 / 32), buchstab t) ≤ (3446526507 / 200000000000) := by
  apply buchstab_integral_enclosure (37 / 16) (75 / 32) (17230148557 / 1000000000000) (3446526507 / 200000000000) (1359668577 / 5000000000) (543867431 / 2000000000) (134230203 / 10000000000) (33557551 / 2500000000) (117652487 / 5000000000) (9412199 / 400000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((37 / 16) : ℝ) - 1 = (21 / 16) by norm_num] using buchstab_grid_10_qa
  · simpa only [show ((75 / 32) : ℝ) / (37 / 16) = (75 / 74) by norm_num] using buchstab_grid_10_qr
  · simpa only [show (((75 / 32) : ℝ) - 1) / ((37 / 16) - 1) = (43 / 42) by norm_num] using buchstab_grid_10_qs
  · norm_num
  · norm_num

theorem buchstab_grid_11_qa : ((184665133 / 625000000) : ℝ) ≤ Real.log (43 / 32) ∧
    Real.log (43 / 32) ≤ (2954642129 / 10000000000) := by
  apply log_series_enclosure (43 / 32) (184665133 / 625000000) (2954642129 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_11_qr : ((132452267 / 10000000000) : ℝ) ≤ Real.log (76 / 75) ∧
    Real.log (76 / 75) ≤ (33113067 / 2500000000) := by
  apply log_series_enclosure (76 / 75) (132452267 / 10000000000) (33113067 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_11_qs : ((114947591 / 5000000000) : ℝ) ≤ Real.log (44 / 43) ∧
    Real.log (44 / 43) ≤ (229895183 / 10000000000) := by
  apply log_series_enclosure (44 / 43) (114947591 / 5000000000) (229895183 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_11_integral : ((8655026021 / 500000000000) : ℝ) ≤
    (∫ t in ((75 / 32) : ℝ)..(19 / 8), buchstab t) ∧
    (∫ t in ((75 / 32) : ℝ)..(19 / 8), buchstab t) ≤ (4328097893 / 250000000000) := by
  apply buchstab_integral_enclosure (75 / 32) (19 / 8) (8655026021 / 500000000000) (4328097893 / 250000000000) (184665133 / 625000000) (2954642129 / 10000000000) (132452267 / 10000000000) (33113067 / 2500000000) (114947591 / 5000000000) (229895183 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((75 / 32) : ℝ) - 1 = (43 / 32) by norm_num] using buchstab_grid_11_qa
  · simpa only [show ((19 / 8) : ℝ) / (75 / 32) = (76 / 75) by norm_num] using buchstab_grid_11_qr
  · simpa only [show (((19 / 8) : ℝ) - 1) / ((75 / 32) - 1) = (44 / 43) by norm_num] using buchstab_grid_11_qs
  · norm_num
  · norm_num

theorem buchstab_grid_12_qa : ((3184537311 / 10000000000) : ℝ) ≤ Real.log (11 / 8) ∧
    Real.log (11 / 8) ≤ (99516791 / 312500000) := by
  apply log_series_enclosure (11 / 8) (3184537311 / 10000000000) (99516791 / 312500000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_12_qr : ((26144163 / 2000000000) : ℝ) ≤ Real.log (77 / 76) ∧
    Real.log (77 / 76) ≤ (8170051 / 625000000) := by
  apply log_series_enclosure (77 / 76) (26144163 / 2000000000) (8170051 / 625000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_12_qs : ((112364279 / 5000000000) : ℝ) ≤ Real.log (45 / 44) ∧
    Real.log (45 / 44) ≤ (224728559 / 10000000000) := by
  apply log_series_enclosure (45 / 44) (112364279 / 5000000000) (224728559 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_12_integral : ((8690475663 / 500000000000) : ℝ) ≤
    (∫ t in ((19 / 8) : ℝ)..(77 / 32), buchstab t) ∧
    (∫ t in ((19 / 8) : ℝ)..(77 / 32), buchstab t) ≤ (4345789381 / 250000000000) := by
  apply buchstab_integral_enclosure (19 / 8) (77 / 32) (8690475663 / 500000000000) (4345789381 / 250000000000) (3184537311 / 10000000000) (99516791 / 312500000) (26144163 / 2000000000) (8170051 / 625000000) (112364279 / 5000000000) (224728559 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((19 / 8) : ℝ) - 1 = (11 / 8) by norm_num] using buchstab_grid_12_qa
  · simpa only [show ((77 / 32) : ℝ) / (19 / 8) = (77 / 76) by norm_num] using buchstab_grid_12_qr
  · simpa only [show (((77 / 32) : ℝ) - 1) / ((19 / 8) - 1) = (45 / 44) by norm_num] using buchstab_grid_12_qs
  · norm_num
  · norm_num

theorem buchstab_grid_13_qa : ((3409265869 / 10000000000) : ℝ) ≤ Real.log (45 / 32) ∧
    Real.log (45 / 32) ≤ (340926587 / 1000000000) := by
  apply log_series_enclosure (45 / 32) (3409265869 / 10000000000) (340926587 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_13_qr : ((2016157 / 156250000) : ℝ) ≤ Real.log (78 / 77) ∧
    Real.log (78 / 77) ≤ (129034049 / 10000000000) := by
  apply log_series_enclosure (78 / 77) (2016157 / 156250000) (129034049 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_13_qs : ((219789067 / 10000000000) : ℝ) ≤ Real.log (46 / 45) ∧
    Real.log (46 / 45) ≤ (54947267 / 2500000000) := by
  apply log_series_enclosure (46 / 45) (219789067 / 10000000000) (54947267 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_13_integral : ((1744349867 / 100000000000) : ℝ) ≤
    (∫ t in ((77 / 32) : ℝ)..(39 / 16), buchstab t) ∧
    (∫ t in ((77 / 32) : ℝ)..(39 / 16), buchstab t) ≤ (4361395373 / 250000000000) := by
  apply buchstab_integral_enclosure (77 / 32) (39 / 16) (1744349867 / 100000000000) (4361395373 / 250000000000) (3409265869 / 10000000000) (340926587 / 1000000000) (2016157 / 156250000) (129034049 / 10000000000) (219789067 / 10000000000) (54947267 / 2500000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((77 / 32) : ℝ) - 1 = (45 / 32) by norm_num] using buchstab_grid_13_qa
  · simpa only [show ((39 / 16) : ℝ) / (77 / 32) = (78 / 77) by norm_num] using buchstab_grid_13_qr
  · simpa only [show (((39 / 16) : ℝ) - 1) / ((77 / 32) - 1) = (46 / 45) by norm_num] using buchstab_grid_13_qs
  · norm_num
  · norm_num

theorem buchstab_grid_14_qa : ((453631867 / 1250000000) : ℝ) ≤ Real.log (23 / 16) ∧
    Real.log (23 / 16) ≤ (3629054937 / 10000000000) := by
  apply log_series_enclosure (23 / 16) (453631867 / 1250000000) (3629054937 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_14_qr : ((127390257 / 10000000000) : ℝ) ≤ Real.log (79 / 78) ∧
    Real.log (79 / 78) ≤ (63695129 / 5000000000) := by
  apply log_series_enclosure (79 / 78) (127390257 / 10000000000) (63695129 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_14_qs : ((53765513 / 2500000000) : ℝ) ≤ Real.log (47 / 46) ∧
    Real.log (47 / 46) ≤ (215062053 / 10000000000) := by
  apply log_series_enclosure (47 / 46) (53765513 / 2500000000) (215062053 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_14_integral : ((8749146567 / 500000000000) : ℝ) ≤
    (∫ t in ((39 / 16) : ℝ)..(79 / 32), buchstab t) ∧
    (∫ t in ((39 / 16) : ℝ)..(79 / 32), buchstab t) ≤ (17500261961 / 1000000000000) := by
  apply buchstab_integral_enclosure (39 / 16) (79 / 32) (8749146567 / 500000000000) (17500261961 / 1000000000000) (453631867 / 1250000000) (3629054937 / 10000000000) (127390257 / 10000000000) (63695129 / 5000000000) (53765513 / 2500000000) (215062053 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((39 / 16) : ℝ) - 1 = (23 / 16) by norm_num] using buchstab_grid_14_qa
  · simpa only [show ((79 / 32) : ℝ) / (39 / 16) = (79 / 78) by norm_num] using buchstab_grid_14_qr
  · simpa only [show (((79 / 32) : ℝ) - 1) / ((39 / 16) - 1) = (47 / 46) by norm_num] using buchstab_grid_14_qs
  · norm_num
  · norm_num

theorem buchstab_grid_15_qa : ((3844116989 / 10000000000) : ℝ) ≤ Real.log (47 / 32) ∧
    Real.log (47 / 32) ≤ (384411699 / 1000000000) := by
  apply log_series_enclosure (47 / 32) (3844116989 / 10000000000) (384411699 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_15_qr : ((62893911 / 5000000000) : ℝ) ≤ Real.log (80 / 79) ∧
    Real.log (80 / 79) ≤ (125787823 / 10000000000) := by
  apply log_series_enclosure (80 / 79) (62893911 / 5000000000) (125787823 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_15_qs : ((210534091 / 10000000000) : ℝ) ≤ Real.log (48 / 47) ∧
    Real.log (48 / 47) ≤ (52633523 / 2500000000) := by
  apply log_series_enclosure (48 / 47) (210534091 / 10000000000) (52633523 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_15_integral : ((17545887029 / 1000000000000) : ℝ) ≤
    (∫ t in ((79 / 32) : ℝ)..(5 / 2), buchstab t) ∧
    (∫ t in ((79 / 32) : ℝ)..(5 / 2), buchstab t) ≤ (8773874789 / 500000000000) := by
  apply buchstab_integral_enclosure (79 / 32) (5 / 2) (17545887029 / 1000000000000) (8773874789 / 500000000000) (3844116989 / 10000000000) (384411699 / 1000000000) (62893911 / 5000000000) (125787823 / 10000000000) (210534091 / 10000000000) (52633523 / 2500000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((79 / 32) : ℝ) - 1 = (47 / 32) by norm_num] using buchstab_grid_15_qa
  · simpa only [show ((5 / 2) : ℝ) / (79 / 32) = (80 / 79) by norm_num] using buchstab_grid_15_qr
  · simpa only [show (((5 / 2) : ℝ) - 1) / ((79 / 32) - 1) = (48 / 47) by norm_num] using buchstab_grid_15_qs
  · norm_num
  · norm_num

end
end Erdos421
