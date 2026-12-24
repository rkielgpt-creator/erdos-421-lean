module

public import Erdos421.BuchstabIntegralEstimates


@[expose] public section

/-! Rational certificates for eight explicit Buchstab integration cells.
The numerical conditions are checked by Lean kernel proof terms. -/

namespace Erdos421
noncomputable section
open MeasureTheory
set_option maxHeartbeats 2000000

theorem buchstab_grid_0_qa : (0 : ℝ) ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  apply log_series_enclosure 1 0 0 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_0_qr : ((31008373 / 2000000000) : ℝ) ≤ Real.log (65 / 64) ∧
    Real.log (65 / 64) ≤ (77520933 / 5000000000) := by
  apply log_series_enclosure (65 / 64) (31008373 / 2000000000) (77520933 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_0_qs : ((153858293 / 5000000000) : ℝ) ≤ Real.log (33 / 32) ∧
    Real.log (33 / 32) ≤ (307716587 / 10000000000) := by
  apply log_series_enclosure (33 / 32) (153858293 / 5000000000) (307716587 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_0_integral : ((9838063 / 625000000) : ℝ) ≤
    (∫ t in (2 : ℝ)..(65 / 32), buchstab t) ∧
    (∫ t in (2 : ℝ)..(65 / 32), buchstab t) ≤ (31491627 / 2000000000) := by
  apply buchstab_integral_enclosure 2 (65 / 32) (9838063 / 625000000) (31491627 / 2000000000) 0 0 (31008373 / 2000000000) (77520933 / 5000000000) (153858293 / 5000000000) (307716587 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using buchstab_grid_0_qa
  · simpa only [show ((65 / 32) : ℝ) / 2 = (65 / 64) by norm_num] using buchstab_grid_0_qr
  · simpa only [show (((65 / 32) : ℝ) - 1) / (2 - 1) = (33 / 32) by norm_num] using buchstab_grid_0_qs
  · norm_num
  · norm_num

theorem buchstab_grid_1_qa : ((153858293 / 5000000000) : ℝ) ≤ Real.log (33 / 32) ∧
    Real.log (33 / 32) ≤ (307716587 / 10000000000) := by
  apply log_series_enclosure (33 / 32) (153858293 / 5000000000) (307716587 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_1_qr : ((152674721 / 10000000000) : ℝ) ≤ Real.log (66 / 65) ∧
    Real.log (66 / 65) ≤ (76337361 / 5000000000) := by
  apply log_series_enclosure (66 / 65) (152674721 / 10000000000) (76337361 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_1_qs : ((298529631 / 10000000000) : ℝ) ≤ Real.log (34 / 33) ∧
    Real.log (34 / 33) ≤ (9329051 / 312500000) := by
  apply log_series_enclosure (34 / 33) (298529631 / 10000000000) (9329051 / 312500000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_1_integral : ((7981730971 / 500000000000) : ℝ) ≤
    (∫ t in ((65 / 32) : ℝ)..(33 / 16), buchstab t) ∧
    (∫ t in ((65 / 32) : ℝ)..(33 / 16), buchstab t) ≤ (15968014317 / 1000000000000) := by
  apply buchstab_integral_enclosure (65 / 32) (33 / 16) (7981730971 / 500000000000) (15968014317 / 1000000000000) (153858293 / 5000000000) (307716587 / 10000000000) (152674721 / 10000000000) (76337361 / 5000000000) (298529631 / 10000000000) (9329051 / 312500000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((65 / 32) : ℝ) - 1 = (33 / 32) by norm_num] using buchstab_grid_1_qa
  · simpa only [show ((33 / 16) : ℝ) / (65 / 32) = (66 / 65) by norm_num] using buchstab_grid_1_qr
  · simpa only [show (((33 / 16) : ℝ) - 1) / ((65 / 32) - 1) = (34 / 33) by norm_num] using buchstab_grid_1_qs
  · norm_num
  · norm_num

theorem buchstab_grid_2_qa : ((303123109 / 5000000000) : ℝ) ≤ Real.log (17 / 16) ∧
    Real.log (17 / 16) ≤ (606246219 / 10000000000) := by
  apply log_series_enclosure (17 / 16) (303123109 / 5000000000) (606246219 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_2_qr : ((150378773 / 10000000000) : ℝ) ≤ Real.log (67 / 66) ∧
    Real.log (67 / 66) ≤ (75189387 / 5000000000) := by
  apply log_series_enclosure (67 / 66) (150378773 / 10000000000) (75189387 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_2_qs : ((36234421 / 1250000000) : ℝ) ≤ Real.log (35 / 34) ∧
    Real.log (35 / 34) ≤ (289875369 / 10000000000) := by
  apply log_series_enclosure (35 / 34) (36234421 / 1250000000) (289875369 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_2_integral : ((8082953449 / 500000000000) : ℝ) ≤
    (∫ t in ((33 / 16) : ℝ)..(67 / 32), buchstab t) ∧
    (∫ t in ((33 / 16) : ℝ)..(67 / 32), buchstab t) ≤ (2021266757 / 125000000000) := by
  apply buchstab_integral_enclosure (33 / 16) (67 / 32) (8082953449 / 500000000000) (2021266757 / 125000000000) (303123109 / 5000000000) (606246219 / 10000000000) (150378773 / 10000000000) (75189387 / 5000000000) (36234421 / 1250000000) (289875369 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((33 / 16) : ℝ) - 1 = (17 / 16) by norm_num] using buchstab_grid_2_qa
  · simpa only [show ((67 / 32) : ℝ) / (33 / 16) = (67 / 66) by norm_num] using buchstab_grid_2_qr
  · simpa only [show (((67 / 32) : ℝ) - 1) / ((33 / 16) - 1) = (35 / 34) by norm_num] using buchstab_grid_2_qs
  · norm_num
  · norm_num

theorem buchstab_grid_3_qa : ((448060793 / 5000000000) : ℝ) ≤ Real.log (35 / 32) ∧
    Real.log (35 / 32) ≤ (896121587 / 10000000000) := by
  apply log_series_enclosure (35 / 32) (448060793 / 5000000000) (896121587 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_3_qr : ((148150857 / 10000000000) : ℝ) ≤ Real.log (68 / 67) ∧
    Real.log (68 / 67) ≤ (74075429 / 5000000000) := by
  apply log_series_enclosure (68 / 67) (148150857 / 10000000000) (74075429 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_3_qs : ((281708769 / 10000000000) : ℝ) ≤ Real.log (36 / 35) ∧
    Real.log (36 / 35) ≤ (28170877 / 1000000000) := by
  apply log_series_enclosure (36 / 35) (281708769 / 10000000000) (28170877 / 1000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_3_integral : ((653995459 / 40000000000) : ℝ) ≤
    (∫ t in ((67 / 32) : ℝ)..(17 / 8), buchstab t) ∧
    (∫ t in ((67 / 32) : ℝ)..(17 / 8), buchstab t) ≤ (817690959 / 50000000000) := by
  apply buchstab_integral_enclosure (67 / 32) (17 / 8) (653995459 / 40000000000) (817690959 / 50000000000) (448060793 / 5000000000) (896121587 / 10000000000) (148150857 / 10000000000) (74075429 / 5000000000) (281708769 / 10000000000) (28170877 / 1000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((67 / 32) : ℝ) - 1 = (35 / 32) by norm_num] using buchstab_grid_3_qa
  · simpa only [show ((17 / 8) : ℝ) / (67 / 32) = (68 / 67) by norm_num] using buchstab_grid_3_qr
  · simpa only [show (((17 / 8) : ℝ) - 1) / ((67 / 32) - 1) = (36 / 35) by norm_num] using buchstab_grid_3_qs
  · norm_num
  · norm_num

theorem buchstab_grid_4_qa : ((294457589 / 2500000000) : ℝ) ≤ Real.log (9 / 8) ∧
    Real.log (9 / 8) ≤ (1177830357 / 10000000000) := by
  apply log_series_enclosure (9 / 8) (294457589 / 2500000000) (1177830357 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_4_qr : ((72993997 / 5000000000) : ℝ) ≤ Real.log (69 / 68) ∧
    Real.log (69 / 68) ≤ (29197599 / 2000000000) := by
  apply log_series_enclosure (69 / 68) (72993997 / 5000000000) (29197599 / 2000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_4_qs : ((273989741 / 10000000000) : ℝ) ≤ Real.log (37 / 36) ∧
    Real.log (37 / 36) ≤ (136994871 / 5000000000) := by
  apply log_series_enclosure (37 / 36) (273989741 / 10000000000) (136994871 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_4_integral : ((16516893059 / 1000000000000) : ℝ) ≤
    (∫ t in ((17 / 8) : ℝ)..(69 / 32), buchstab t) ∧
    (∫ t in ((17 / 8) : ℝ)..(69 / 32), buchstab t) ≤ (16520558123 / 1000000000000) := by
  apply buchstab_integral_enclosure (17 / 8) (69 / 32) (16516893059 / 1000000000000) (16520558123 / 1000000000000) (294457589 / 2500000000) (1177830357 / 10000000000) (72993997 / 5000000000) (29197599 / 2000000000) (273989741 / 10000000000) (136994871 / 5000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((17 / 8) : ℝ) - 1 = (9 / 8) by norm_num] using buchstab_grid_4_qa
  · simpa only [show ((69 / 32) : ℝ) / (17 / 8) = (69 / 68) by norm_num] using buchstab_grid_4_qr
  · simpa only [show (((69 / 32) : ℝ) - 1) / ((17 / 8) - 1) = (37 / 36) by norm_num] using buchstab_grid_4_qs
  · norm_num
  · norm_num

theorem buchstab_grid_5_qa : ((725910049 / 5000000000) : ℝ) ≤ Real.log (37 / 32) ∧
    Real.log (37 / 32) ≤ (1451820099 / 10000000000) := by
  apply log_series_enclosure (37 / 32) (725910049 / 5000000000) (1451820099 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_5_qr : ((71943687 / 5000000000) : ℝ) ≤ Real.log (70 / 69) ∧
    Real.log (70 / 69) ≤ (1151099 / 80000000) := by
  apply log_series_enclosure (70 / 69) (71943687 / 5000000000) (1151099 / 80000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_5_qs : ((26668247 / 1000000000) : ℝ) ≤ Real.log (38 / 37) ∧
    Real.log (38 / 37) ≤ (266682471 / 10000000000) := by
  apply log_series_enclosure (38 / 37) (26668247 / 1000000000) (266682471 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_5_integral : ((16668277523 / 1000000000000) : ℝ) ≤
    (∫ t in ((69 / 32) : ℝ)..(35 / 16), buchstab t) ∧
    (∫ t in ((69 / 32) : ℝ)..(35 / 16), buchstab t) ≤ (16671699431 / 1000000000000) := by
  apply buchstab_integral_enclosure (69 / 32) (35 / 16) (16668277523 / 1000000000000) (16671699431 / 1000000000000) (725910049 / 5000000000) (1451820099 / 10000000000) (71943687 / 5000000000) (1151099 / 80000000) (26668247 / 1000000000) (266682471 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((69 / 32) : ℝ) - 1 = (37 / 32) by norm_num] using buchstab_grid_5_qa
  · simpa only [show ((35 / 16) : ℝ) / (69 / 32) = (70 / 69) by norm_num] using buchstab_grid_5_qr
  · simpa only [show (((35 / 16) : ℝ) - 1) / ((69 / 32) - 1) = (38 / 37) by norm_num] using buchstab_grid_5_qs
  · norm_num
  · norm_num

theorem buchstab_grid_6_qa : ((1718502569 / 10000000000) : ℝ) ≤ Real.log (19 / 16) ∧
    Real.log (19 / 16) ≤ (171850257 / 1000000000) := by
  apply log_series_enclosure (19 / 16) (1718502569 / 10000000000) (171850257 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_6_qr : ((141846349 / 10000000000) : ℝ) ≤ Real.log (71 / 70) ∧
    Real.log (71 / 70) ≤ (2836927 / 200000000) := by
  apply log_series_enclosure (71 / 70) (141846349 / 10000000000) (2836927 / 200000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_6_qs : ((16234679 / 625000000) : ℝ) ≤ Real.log (39 / 38) ∧
    Real.log (39 / 38) ≤ (51950973 / 2000000000) := by
  apply log_series_enclosure (39 / 38) (16234679 / 625000000) (51950973 / 2000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_6_integral : ((4201316669 / 250000000000) : ℝ) ≤
    (∫ t in ((35 / 16) : ℝ)..(71 / 32), buchstab t) ∧
    (∫ t in ((35 / 16) : ℝ)..(71 / 32), buchstab t) ≤ (16808466939 / 1000000000000) := by
  apply buchstab_integral_enclosure (35 / 16) (71 / 32) (4201316669 / 250000000000) (16808466939 / 1000000000000) (1718502569 / 10000000000) (171850257 / 1000000000) (141846349 / 10000000000) (2836927 / 200000000) (16234679 / 625000000) (51950973 / 2000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((35 / 16) : ℝ) - 1 = (19 / 16) by norm_num] using buchstab_grid_6_qa
  · simpa only [show ((71 / 32) : ℝ) / (35 / 16) = (71 / 70) by norm_num] using buchstab_grid_6_qr
  · simpa only [show (((71 / 32) : ℝ) - 1) / ((35 / 16) - 1) = (39 / 38) by norm_num] using buchstab_grid_6_qs
  · norm_num
  · norm_num

theorem buchstab_grid_7_qa : ((1978257433 / 10000000000) : ℝ) ≤ Real.log (39 / 32) ∧
    Real.log (39 / 32) ≤ (989128717 / 5000000000) := by
  apply log_series_enclosure (39 / 32) (1978257433 / 10000000000) (989128717 / 5000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_7_qr : ((139862419 / 10000000000) : ℝ) ≤ Real.log (72 / 71) ∧
    Real.log (72 / 71) ≤ (6993121 / 500000000) := by
  apply log_series_enclosure (72 / 71) (139862419 / 10000000000) (6993121 / 500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_7_qs : ((253178079 / 10000000000) : ℝ) ≤ Real.log (40 / 39) ∧
    Real.log (40 / 39) ≤ (1582363 / 62500000) := by
  apply log_series_enclosure (40 / 39) (253178079 / 10000000000) (1582363 / 62500000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_7_integral : ((3385795263 / 200000000000) : ℝ) ≤
    (∫ t in ((71 / 32) : ℝ)..(9 / 4), buchstab t) ∧
    (∫ t in ((71 / 32) : ℝ)..(9 / 4), buchstab t) ≤ (16931973573 / 1000000000000) := by
  apply buchstab_integral_enclosure (71 / 32) (9 / 4) (3385795263 / 200000000000) (16931973573 / 1000000000000) (1978257433 / 10000000000) (989128717 / 5000000000) (139862419 / 10000000000) (6993121 / 500000000) (253178079 / 10000000000) (1582363 / 62500000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((71 / 32) : ℝ) - 1 = (39 / 32) by norm_num] using buchstab_grid_7_qa
  · simpa only [show ((9 / 4) : ℝ) / (71 / 32) = (72 / 71) by norm_num] using buchstab_grid_7_qr
  · simpa only [show (((9 / 4) : ℝ) - 1) / ((71 / 32) - 1) = (40 / 39) by norm_num] using buchstab_grid_7_qs
  · norm_num
  · norm_num

end
end Erdos421
