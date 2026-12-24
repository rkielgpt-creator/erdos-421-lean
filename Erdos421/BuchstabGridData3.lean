module

public import Erdos421.BuchstabIntegralEstimates


@[expose] public section

/-! Rational certificates for eight explicit Buchstab integration cells.
The numerical conditions are checked by Lean kernel proof terms. -/

namespace Erdos421
noncomputable section
open MeasureTheory
set_option maxHeartbeats 2000000

theorem buchstab_grid_24_qa : ((5596157867 / 10000000000) : ℝ) ≤ Real.log (7 / 4) ∧
    Real.log (7 / 4) ≤ (559615789 / 1000000000) := by
  apply log_series_enclosure (7 / 4) (5596157867 / 10000000000) (559615789 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_24_qr : ((3531111 / 312500000) : ℝ) ≤ Real.log (89 / 88) ∧
    Real.log (89 / 88) ≤ (112995553 / 10000000000) := by
  apply log_series_enclosure (89 / 88) (3531111 / 312500000) (112995553 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_24_qs : ((17699577 / 1000000000) : ℝ) ≤ Real.log (57 / 56) ∧
    Real.log (57 / 56) ≤ (176995771 / 10000000000) := by
  apply log_series_enclosure (57 / 56) (17699577 / 1000000000) (176995771 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_24_integral : ((17722481547 / 1000000000000) : ℝ) ≤
    (∫ t in ((11 / 4) : ℝ)..(89 / 32), buchstab t) ∧
    (∫ t in ((11 / 4) : ℝ)..(89 / 32), buchstab t) ≤ (8861831863 / 500000000000) := by
  apply buchstab_integral_enclosure (11 / 4) (89 / 32) (17722481547 / 1000000000000) (8861831863 / 500000000000) (5596157867 / 10000000000) (559615789 / 1000000000) (3531111 / 312500000) (112995553 / 10000000000) (17699577 / 1000000000) (176995771 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((11 / 4) : ℝ) - 1 = (7 / 4) by norm_num] using buchstab_grid_24_qa
  · simpa only [show ((89 / 32) : ℝ) / (11 / 4) = (89 / 88) by norm_num] using buchstab_grid_24_qr
  · simpa only [show (((89 / 32) : ℝ) - 1) / ((11 / 4) - 1) = (57 / 56) by norm_num] using buchstab_grid_24_qs
  · norm_num
  · norm_num

theorem buchstab_grid_25_qa : ((5773153629 / 10000000000) : ℝ) ≤ Real.log (57 / 32) ∧
    Real.log (57 / 32) ≤ (577315367 / 1000000000) := by
  apply log_series_enclosure (57 / 32) (5773153629 / 10000000000) (577315367 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_25_qr : ((22346601 / 2000000000) : ℝ) ≤ Real.log (90 / 89) ∧
    Real.log (90 / 89) ≤ (55866503 / 5000000000) := by
  apply log_series_enclosure (90 / 89) (22346601 / 2000000000) (55866503 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_25_qs : ((173917427 / 10000000000) : ℝ) ≤ Real.log (58 / 57) ∧
    Real.log (58 / 57) ≤ (43479357 / 2500000000) := by
  apply log_series_enclosure (58 / 57) (173917427 / 10000000000) (43479357 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_25_integral : ((8860259343 / 500000000000) : ℝ) ≤
    (∫ t in ((89 / 32) : ℝ)..(45 / 16), buchstab t) ∧
    (∫ t in ((89 / 32) : ℝ)..(45 / 16), buchstab t) ≤ (17721647681 / 1000000000000) := by
  apply buchstab_integral_enclosure (89 / 32) (45 / 16) (8860259343 / 500000000000) (17721647681 / 1000000000000) (5773153629 / 10000000000) (577315367 / 1000000000) (22346601 / 2000000000) (55866503 / 5000000000) (173917427 / 10000000000) (43479357 / 2500000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((89 / 32) : ℝ) - 1 = (57 / 32) by norm_num] using buchstab_grid_25_qa
  · simpa only [show ((45 / 16) : ℝ) / (89 / 32) = (90 / 89) by norm_num] using buchstab_grid_25_qr
  · simpa only [show (((45 / 16) : ℝ) - 1) / ((89 / 32) - 1) = (58 / 57) by norm_num] using buchstab_grid_25_qs
  · norm_num
  · norm_num

theorem buchstab_grid_26_qa : ((18584597 / 31250000) : ℝ) ≤ Real.log (29 / 16) ∧
    Real.log (29 / 16) ≤ (743383889 / 1250000000) := by
  apply log_series_enclosure (29 / 16) (18584597 / 31250000) (743383889 / 1250000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_26_qr : ((110498361 / 10000000000) : ℝ) ≤ Real.log (91 / 90) ∧
    Real.log (91 / 90) ≤ (55249181 / 5000000000) := by
  apply log_series_enclosure (91 / 90) (110498361 / 10000000000) (55249181 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_26_qs : ((170944333 / 10000000000) : ℝ) ≤ Real.log (59 / 58) ∧
    Real.log (59 / 58) ≤ (85472167 / 5000000000) := by
  apply log_series_enclosure (59 / 58) (170944333 / 10000000000) (85472167 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_26_integral : ((885762781 / 50000000000) : ℝ) ≤
    (∫ t in ((45 / 16) : ℝ)..(91 / 32), buchstab t) ∧
    (∫ t in ((45 / 16) : ℝ)..(91 / 32), buchstab t) ≤ (885816709 / 50000000000) := by
  apply buchstab_integral_enclosure (45 / 16) (91 / 32) (885762781 / 50000000000) (885816709 / 50000000000) (18584597 / 31250000) (743383889 / 1250000000) (110498361 / 10000000000) (55249181 / 5000000000) (170944333 / 10000000000) (85472167 / 5000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((45 / 16) : ℝ) - 1 = (29 / 16) by norm_num] using buchstab_grid_26_qa
  · simpa only [show ((91 / 32) : ℝ) / (45 / 16) = (91 / 90) by norm_num] using buchstab_grid_26_qr
  · simpa only [show (((91 / 32) : ℝ) - 1) / ((45 / 16) - 1) = (59 / 58) by norm_num] using buchstab_grid_26_qs
  · norm_num
  · norm_num

theorem buchstab_grid_27_qa : ((1529503837 / 2500000000) : ℝ) ≤ Real.log (59 / 32) ∧
    Real.log (59 / 32) ≤ (6118015469 / 10000000000) := by
  apply log_series_enclosure (59 / 32) (1529503837 / 2500000000) (6118015469 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_27_qr : ((21858141 / 2000000000) : ℝ) ≤ Real.log (92 / 91) ∧
    Real.log (92 / 91) ≤ (54645353 / 5000000000) := by
  apply log_series_enclosure (92 / 91) (21858141 / 2000000000) (54645353 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_27_qs : ((168071183 / 10000000000) : ℝ) ≤ Real.log (60 / 59) ∧
    Real.log (60 / 59) ≤ (10504449 / 625000000) := by
  apply log_series_enclosure (60 / 59) (168071183 / 10000000000) (10504449 / 625000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_27_integral : ((1770691229 / 100000000000) : ℝ) ≤
    (∫ t in ((91 / 32) : ℝ)..(23 / 8), buchstab t) ∧
    (∫ t in ((91 / 32) : ℝ)..(23 / 8), buchstab t) ≤ (3541588677 / 200000000000) := by
  apply buchstab_integral_enclosure (91 / 32) (23 / 8) (1770691229 / 100000000000) (3541588677 / 200000000000) (1529503837 / 2500000000) (6118015469 / 10000000000) (21858141 / 2000000000) (54645353 / 5000000000) (168071183 / 10000000000) (10504449 / 625000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((91 / 32) : ℝ) - 1 = (59 / 32) by norm_num] using buchstab_grid_27_qa
  · simpa only [show ((23 / 8) : ℝ) / (91 / 32) = (92 / 91) by norm_num] using buchstab_grid_27_qr
  · simpa only [show (((23 / 8) : ℝ) - 1) / ((91 / 32) - 1) = (60 / 59) by norm_num] using buchstab_grid_27_qs
  · norm_num
  · norm_num

theorem buchstab_grid_28_qa : ((628608649 / 1000000000) : ℝ) ≤ Real.log (15 / 8) ∧
    Real.log (15 / 8) ≤ (628608669 / 1000000000) := by
  apply log_series_enclosure (15 / 8) (628608649 / 1000000000) (628608669 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_28_qr : ((108109161 / 10000000000) : ℝ) ≤ Real.log (93 / 92) ∧
    Real.log (93 / 92) ≤ (54054581 / 5000000000) := by
  apply log_series_enclosure (93 / 92) (108109161 / 10000000000) (54054581 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_28_qs : ((165293019 / 10000000000) : ℝ) ≤ Real.log (61 / 60) ∧
    Real.log (61 / 60) ≤ (8264651 / 500000000) := by
  apply log_series_enclosure (61 / 60) (165293019 / 10000000000) (8264651 / 500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_28_integral : ((17695694001 / 1000000000000) : ℝ) ≤
    (∫ t in ((23 / 8) : ℝ)..(93 / 32), buchstab t) ∧
    (∫ t in ((23 / 8) : ℝ)..(93 / 32), buchstab t) ≤ (1769668039 / 100000000000) := by
  apply buchstab_integral_enclosure (23 / 8) (93 / 32) (17695694001 / 1000000000000) (1769668039 / 100000000000) (628608649 / 1000000000) (628608669 / 1000000000) (108109161 / 10000000000) (54054581 / 5000000000) (165293019 / 10000000000) (8264651 / 500000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((23 / 8) : ℝ) - 1 = (15 / 8) by norm_num] using buchstab_grid_28_qa
  · simpa only [show ((93 / 32) : ℝ) / (23 / 8) = (93 / 92) by norm_num] using buchstab_grid_28_qr
  · simpa only [show (((93 / 32) : ℝ) - 1) / ((23 / 8) - 1) = (61 / 60) by norm_num] using buchstab_grid_28_qs
  · norm_num
  · norm_num

theorem buchstab_grid_29_qa : ((3225689723 / 5000000000) : ℝ) ≤ Real.log (61 / 32) ∧
    Real.log (61 / 32) ≤ (6451379769 / 10000000000) := by
  apply log_series_enclosure (61 / 32) (3225689723 / 5000000000) (6451379769 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_29_qr : ((106952891 / 10000000000) : ℝ) ≤ Real.log (94 / 93) ∧
    Real.log (94 / 93) ≤ (26738223 / 2500000000) := by
  apply log_series_enclosure (94 / 93) (106952891 / 10000000000) (26738223 / 2500000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_29_qs : ((20325651 / 1250000000) : ℝ) ≤ Real.log (62 / 61) ∧
    Real.log (62 / 61) ≤ (162605209 / 10000000000) := by
  apply log_series_enclosure (62 / 61) (20325651 / 1250000000) (162605209 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_29_integral : ((4420447977 / 250000000000) : ℝ) ≤
    (∫ t in ((93 / 32) : ℝ)..(47 / 16), buchstab t) ∧
    (∫ t in ((93 / 32) : ℝ)..(47 / 16), buchstab t) ≤ (8841368199 / 500000000000) := by
  apply buchstab_integral_enclosure (93 / 32) (47 / 16) (4420447977 / 250000000000) (8841368199 / 500000000000) (3225689723 / 5000000000) (6451379769 / 10000000000) (106952891 / 10000000000) (26738223 / 2500000000) (20325651 / 1250000000) (162605209 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((93 / 32) : ℝ) - 1 = (61 / 32) by norm_num] using buchstab_grid_29_qa
  · simpa only [show ((47 / 16) : ℝ) / (93 / 32) = (94 / 93) by norm_num] using buchstab_grid_29_qr
  · simpa only [show (((47 / 16) : ℝ) - 1) / ((93 / 32) - 1) = (62 / 61) by norm_num] using buchstab_grid_29_qs
  · norm_num
  · norm_num

theorem buchstab_grid_30_qa : ((3306992279 / 5000000000) : ℝ) ≤ Real.log (31 / 16) ∧
    Real.log (31 / 16) ≤ (1653496267 / 2500000000) := by
  apply log_series_enclosure (31 / 16) (3306992279 / 5000000000) (1653496267 / 2500000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_30_qr : ((105821093 / 10000000000) : ℝ) ≤ Real.log (95 / 94) ∧
    Real.log (95 / 94) ≤ (52910547 / 5000000000) := by
  apply log_series_enclosure (95 / 94) (105821093 / 10000000000) (52910547 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_30_qs : ((160003413 / 10000000000) : ℝ) ≤ Real.log (63 / 62) ∧
    Real.log (63 / 62) ≤ (80001707 / 5000000000) := by
  apply log_series_enclosure (63 / 62) (160003413 / 10000000000) (80001707 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_30_integral : ((1104086541 / 62500000000) : ℝ) ≤
    (∫ t in ((47 / 16) : ℝ)..(95 / 32), buchstab t) ∧
    (∫ t in ((47 / 16) : ℝ)..(95 / 32), buchstab t) ≤ (8833144891 / 500000000000) := by
  apply buchstab_integral_enclosure (47 / 16) (95 / 32) (1104086541 / 62500000000) (8833144891 / 500000000000) (3306992279 / 5000000000) (1653496267 / 2500000000) (105821093 / 10000000000) (52910547 / 5000000000) (160003413 / 10000000000) (80001707 / 5000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((47 / 16) : ℝ) - 1 = (31 / 16) by norm_num] using buchstab_grid_30_qa
  · simpa only [show ((95 / 32) : ℝ) / (47 / 16) = (95 / 94) by norm_num] using buchstab_grid_30_qr
  · simpa only [show (((95 / 32) : ℝ) - 1) / ((47 / 16) - 1) = (63 / 62) by norm_num] using buchstab_grid_30_qs
  · norm_num
  · norm_num

theorem buchstab_grid_31_qa : ((6773987827 / 10000000000) : ℝ) ≤ Real.log (63 / 32) ∧
    Real.log (63 / 32) ≤ (1354797723 / 2000000000) := by
  apply log_series_enclosure (63 / 32) (6773987827 / 10000000000) (1354797723 / 2000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_31_qr : ((52356499 / 5000000000) : ℝ) ≤ Real.log (96 / 95) ∧
    Real.log (96 / 95) ≤ (104712999 / 10000000000) := by
  apply log_series_enclosure (96 / 95) (52356499 / 5000000000) (104712999 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_31_qs : ((157483569 / 10000000000) : ℝ) ≤ Real.log (64 / 63) ∧
    Real.log (64 / 63) ≤ (15748357 / 1000000000) := by
  apply log_series_enclosure (64 / 63) (157483569 / 10000000000) (15748357 / 1000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_31_integral : ((705865559 / 40000000000) : ℝ) ≤
    (∫ t in ((95 / 32) : ℝ)..3, buchstab t) ∧
    (∫ t in ((95 / 32) : ℝ)..3, buchstab t) ≤ (352950141 / 20000000000) := by
  apply buchstab_integral_enclosure (95 / 32) 3 (705865559 / 40000000000) (352950141 / 20000000000) (6773987827 / 10000000000) (1354797723 / 2000000000) (52356499 / 5000000000) (104712999 / 10000000000) (157483569 / 10000000000) (15748357 / 1000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((95 / 32) : ℝ) - 1 = (63 / 32) by norm_num] using buchstab_grid_31_qa
  · simpa only [show (3 : ℝ) / (95 / 32) = (96 / 95) by norm_num] using buchstab_grid_31_qr
  · simpa only [show ((3 : ℝ) - 1) / ((95 / 32) - 1) = (64 / 63) by norm_num] using buchstab_grid_31_qs
  · norm_num
  · norm_num

end
end Erdos421
