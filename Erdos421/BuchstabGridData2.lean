module

public import Erdos421.BuchstabIntegralEstimates


@[expose] public section

/-! Rational certificates for eight explicit Buchstab integration cells.
The numerical conditions are checked by Lean kernel proof terms. -/

namespace Erdos421
noncomputable section
open MeasureTheory
set_option maxHeartbeats 2000000

theorem buchstab_grid_16_qa : ((4054651081 / 10000000000) : ℝ) ≤ Real.log (3 / 2) ∧
    Real.log (3 / 2) ≤ (2027325541 / 5000000000) := by
  apply log_series_enclosure (3 / 2) (4054651081 / 10000000000) (2027325541 / 5000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_16_qr : ((124225199 / 10000000000) : ℝ) ≤ Real.log (81 / 80) ∧
    Real.log (81 / 80) ≤ (310563 / 25000000) := by
  apply log_series_enclosure (81 / 80) (124225199 / 10000000000) (310563 / 25000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_16_qs : ((25774109 / 1250000000) : ℝ) ≤ Real.log (49 / 48) ∧
    Real.log (49 / 48) ≤ (206192873 / 10000000000) := by
  apply log_series_enclosure (49 / 48) (25774109 / 1250000000) (206192873 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_16_integral : ((8793393537 / 500000000000) : ℝ) ≤
    (∫ t in ((5 / 2) : ℝ)..(81 / 32), buchstab t) ∧
    (∫ t in ((5 / 2) : ℝ)..(81 / 32), buchstab t) ≤ (2198568977 / 125000000000) := by
  apply buchstab_integral_enclosure (5 / 2) (81 / 32) (8793393537 / 500000000000) (2198568977 / 125000000000) (4054651081 / 10000000000) (2027325541 / 5000000000) (124225199 / 10000000000) (310563 / 25000000) (25774109 / 1250000000) (206192873 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((5 / 2) : ℝ) - 1 = (3 / 2) by norm_num] using buchstab_grid_16_qa
  · simpa only [show ((81 / 32) : ℝ) / (5 / 2) = (81 / 80) by norm_num] using buchstab_grid_16_qr
  · simpa only [show (((81 / 32) : ℝ) - 1) / ((5 / 2) - 1) = (49 / 48) by norm_num] using buchstab_grid_16_qs
  · norm_num
  · norm_num

theorem buchstab_grid_17_qa : ((4260843953 / 10000000000) : ℝ) ≤ Real.log (49 / 32) ∧
    Real.log (49 / 32) ≤ (2130421977 / 5000000000) := by
  apply log_series_enclosure (49 / 32) (4260843953 / 10000000000) (2130421977 / 5000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_17_qr : ((4908037 / 400000000) : ℝ) ≤ Real.log (82 / 81) ∧
    Real.log (82 / 81) ≤ (61350463 / 5000000000) := by
  apply log_series_enclosure (82 / 81) (4908037 / 400000000) (61350463 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_17_qs : ((202027073 / 10000000000) : ℝ) ≤ Real.log (50 / 49) ∧
    Real.log (50 / 49) ≤ (101013537 / 5000000000) := by
  apply log_series_enclosure (50 / 49) (202027073 / 10000000000) (101013537 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_17_integral : ((17621463377 / 1000000000000) : ℝ) ≤
    (∫ t in ((81 / 32) : ℝ)..(41 / 16), buchstab t) ∧
    (∫ t in ((81 / 32) : ℝ)..(41 / 16), buchstab t) ≤ (881156831 / 50000000000) := by
  apply buchstab_integral_enclosure (81 / 32) (41 / 16) (17621463377 / 1000000000000) (881156831 / 50000000000) (4260843953 / 10000000000) (2130421977 / 5000000000) (4908037 / 400000000) (61350463 / 5000000000) (202027073 / 10000000000) (101013537 / 5000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((81 / 32) : ℝ) - 1 = (49 / 32) by norm_num] using buchstab_grid_17_qa
  · simpa only [show ((41 / 16) : ℝ) / (81 / 32) = (82 / 81) by norm_num] using buchstab_grid_17_qr
  · simpa only [show (((41 / 16) : ℝ) - 1) / ((81 / 32) - 1) = (50 / 49) by norm_num] using buchstab_grid_17_qs
  · norm_num
  · norm_num

theorem buchstab_grid_18_qa : ((2231435513 / 5000000000) : ℝ) ≤ Real.log (25 / 16) ∧
    Real.log (25 / 16) ≤ (4462871027 / 10000000000) := by
  apply log_series_enclosure (25 / 16) (2231435513 / 5000000000) (4462871027 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_18_qr : ((24242721 / 2000000000) : ℝ) ≤ Real.log (83 / 82) ∧
    Real.log (83 / 82) ≤ (60606803 / 5000000000) := by
  apply log_series_enclosure (83 / 82) (24242721 / 2000000000) (60606803 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_18_qs : ((6188321 / 312500000) : ℝ) ≤ Real.log (51 / 50) ∧
    Real.log (51 / 50) ≤ (198026273 / 10000000000) := by
  apply log_series_enclosure (51 / 50) (6188321 / 312500000) (198026273 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_18_integral : ((8825174241 / 500000000000) : ℝ) ≤
    (∫ t in ((41 / 16) : ℝ)..(83 / 32), buchstab t) ∧
    (∫ t in ((41 / 16) : ℝ)..(83 / 32), buchstab t) ≤ (17651936183 / 1000000000000) := by
  apply buchstab_integral_enclosure (41 / 16) (83 / 32) (8825174241 / 500000000000) (17651936183 / 1000000000000) (2231435513 / 5000000000) (4462871027 / 10000000000) (24242721 / 2000000000) (60606803 / 5000000000) (6188321 / 312500000) (198026273 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((41 / 16) : ℝ) - 1 = (25 / 16) by norm_num] using buchstab_grid_18_qa
  · simpa only [show ((83 / 32) : ℝ) / (41 / 16) = (83 / 82) by norm_num] using buchstab_grid_18_qr
  · simpa only [show (((83 / 32) : ℝ) - 1) / ((41 / 16) - 1) = (51 / 50) by norm_num] using buchstab_grid_18_qs
  · norm_num
  · norm_num

theorem buchstab_grid_19_qa : ((2330448649 / 5000000000) : ℝ) ≤ Real.log (51 / 32) ∧
    Real.log (51 / 32) ≤ (46608973 / 100000000) := by
  apply log_series_enclosure (51 / 32) (2330448649 / 5000000000) (46608973 / 100000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_19_qr : ((11976191 / 1000000000) : ℝ) ≤ Real.log (84 / 83) ∧
    Real.log (84 / 83) ≤ (119761911 / 10000000000) := by
  apply log_series_enclosure (84 / 83) (11976191 / 1000000000) (119761911 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_19_qs : ((97090429 / 5000000000) : ℝ) ≤ Real.log (52 / 51) ∧
    Real.log (52 / 51) ≤ (194180859 / 10000000000) := by
  apply log_series_enclosure (52 / 51) (97090429 / 5000000000) (194180859 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_19_integral : ((1767384163 / 100000000000) : ℝ) ≤
    (∫ t in ((83 / 32) : ℝ)..(21 / 8), buchstab t) ∧
    (∫ t in ((83 / 32) : ℝ)..(21 / 8), buchstab t) ≤ (1767535003 / 100000000000) := by
  apply buchstab_integral_enclosure (83 / 32) (21 / 8) (1767384163 / 100000000000) (1767535003 / 100000000000) (2330448649 / 5000000000) (46608973 / 100000000) (11976191 / 1000000000) (119761911 / 10000000000) (97090429 / 5000000000) (194180859 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((83 / 32) : ℝ) - 1 = (51 / 32) by norm_num] using buchstab_grid_19_qa
  · simpa only [show ((21 / 8) : ℝ) / (83 / 32) = (84 / 83) by norm_num] using buchstab_grid_19_qr
  · simpa only [show (((21 / 8) : ℝ) - 1) / ((83 / 32) - 1) = (52 / 51) by norm_num] using buchstab_grid_19_qs
  · norm_num
  · norm_num

theorem buchstab_grid_20_qa : ((4855078157 / 10000000000) : ℝ) ≤ Real.log (13 / 8) ∧
    Real.log (13 / 8) ≤ (4855078159 / 10000000000) := by
  apply log_series_enclosure (13 / 8) (4855078157 / 10000000000) (4855078159 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_20_qr : ((924567 / 78125000) : ℝ) ≤ Real.log (85 / 84) ∧
    Real.log (85 / 84) ≤ (118344577 / 10000000000) := by
  apply log_series_enclosure (85 / 84) (924567 / 78125000) (118344577 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_20_qs : ((190481949 / 10000000000) : ℝ) ≤ Real.log (53 / 52) ∧
    Real.log (53 / 52) ≤ (3809639 / 200000000) := by
  apply log_series_enclosure (53 / 52) (190481949 / 10000000000) (3809639 / 200000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_20_integral : ((1105769599 / 62500000000) : ℝ) ≤
    (∫ t in ((21 / 8) : ℝ)..(85 / 32), buchstab t) ∧
    (∫ t in ((21 / 8) : ℝ)..(85 / 32), buchstab t) ≤ (17693747803 / 1000000000000) := by
  apply buchstab_integral_enclosure (21 / 8) (85 / 32) (1105769599 / 62500000000) (17693747803 / 1000000000000) (4855078157 / 10000000000) (4855078159 / 10000000000) (924567 / 78125000) (118344577 / 10000000000) (190481949 / 10000000000) (3809639 / 200000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((21 / 8) : ℝ) - 1 = (13 / 8) by norm_num] using buchstab_grid_20_qa
  · simpa only [show ((85 / 32) : ℝ) / (21 / 8) = (85 / 84) by norm_num] using buchstab_grid_20_qr
  · simpa only [show (((85 / 32) : ℝ) - 1) / ((21 / 8) - 1) = (53 / 52) by norm_num] using buchstab_grid_20_qs
  · norm_num
  · norm_num

theorem buchstab_grid_21_qa : ((1009112021 / 2000000000) : ℝ) ≤ Real.log (53 / 32) ∧
    Real.log (53 / 32) ≤ (5045560109 / 10000000000) := by
  apply log_series_enclosure (53 / 32) (1009112021 / 2000000000) (5045560109 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_21_qr : ((116960397 / 10000000000) : ℝ) ≤ Real.log (86 / 85) ∧
    Real.log (86 / 85) ≤ (58480199 / 5000000000) := by
  apply log_series_enclosure (86 / 85) (116960397 / 10000000000) (58480199 / 5000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_21_qs : ((18692133 / 1000000000) : ℝ) ≤ Real.log (54 / 53) ∧
    Real.log (54 / 53) ≤ (186921331 / 10000000000) := by
  apply log_series_enclosure (54 / 53) (18692133 / 1000000000) (186921331 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_21_integral : ((3541221367 / 200000000000) : ℝ) ≤
    (∫ t in ((85 / 32) : ℝ)..(43 / 16), buchstab t) ∧
    (∫ t in ((85 / 32) : ℝ)..(43 / 16), buchstab t) ≤ (3541494379 / 200000000000) := by
  apply buchstab_integral_enclosure (85 / 32) (43 / 16) (3541221367 / 200000000000) (3541494379 / 200000000000) (1009112021 / 2000000000) (5045560109 / 10000000000) (116960397 / 10000000000) (58480199 / 5000000000) (18692133 / 1000000000) (186921331 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((85 / 32) : ℝ) - 1 = (53 / 32) by norm_num] using buchstab_grid_21_qa
  · simpa only [show ((43 / 16) : ℝ) / (85 / 32) = (86 / 85) by norm_num] using buchstab_grid_21_qr
  · simpa only [show (((43 / 16) : ℝ) - 1) / ((85 / 32) - 1) = (54 / 53) by norm_num] using buchstab_grid_21_qs
  · norm_num
  · norm_num

theorem buchstab_grid_22_qa : ((2616240717 / 5000000000) : ℝ) ≤ Real.log (27 / 16) ∧
    Real.log (27 / 16) ≤ (5232481441 / 10000000000) := by
  apply log_series_enclosure (27 / 16) (2616240717 / 5000000000) (5232481441 / 10000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_22_qr : ((3612757 / 312500000) : ℝ) ≤ Real.log (87 / 86) ∧
    Real.log (87 / 86) ≤ (4624329 / 400000000) := by
  apply log_series_enclosure (87 / 86) (3612757 / 312500000) (4624329 / 400000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_22_qs : ((91745693 / 5000000000) : ℝ) ≤ Real.log (55 / 54) ∧
    Real.log (55 / 54) ≤ (183491387 / 10000000000) := by
  apply log_series_enclosure (55 / 54) (91745693 / 5000000000) (183491387 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_22_integral : ((177155399 / 10000000000) : ℝ) ≤
    (∫ t in ((43 / 16) : ℝ)..(87 / 32), buchstab t) ∧
    (∫ t in ((43 / 16) : ℝ)..(87 / 32), buchstab t) ≤ (8858419859 / 500000000000) := by
  apply buchstab_integral_enclosure (43 / 16) (87 / 32) (177155399 / 10000000000) (8858419859 / 500000000000) (2616240717 / 5000000000) (5232481441 / 10000000000) (3612757 / 312500000) (4624329 / 400000000) (91745693 / 5000000000) (183491387 / 10000000000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((43 / 16) : ℝ) - 1 = (27 / 16) by norm_num] using buchstab_grid_22_qa
  · simpa only [show ((87 / 32) : ℝ) / (43 / 16) = (87 / 86) by norm_num] using buchstab_grid_22_qr
  · simpa only [show (((87 / 32) : ℝ) - 1) / ((43 / 16) - 1) = (55 / 54) by norm_num] using buchstab_grid_22_qs
  · norm_num
  · norm_num

theorem buchstab_grid_23_qa : ((2707986409 / 5000000000) : ℝ) ≤ Real.log (55 / 32) ∧
    Real.log (55 / 32) ≤ (541597283 / 1000000000) := by
  apply log_series_enclosure (55 / 32) (2707986409 / 5000000000) (541597283 / 1000000000) 24
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_23_qr : ((57143479 / 5000000000) : ℝ) ≤ Real.log (88 / 87) ∧
    Real.log (88 / 87) ≤ (114286959 / 10000000000) := by
  apply log_series_enclosure (88 / 87) (57143479 / 5000000000) (114286959 / 10000000000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_23_qs : ((36037011 / 2000000000) : ℝ) ≤ Real.log (56 / 55) ∧
    Real.log (56 / 55) ≤ (5630783 / 312500000) := by
  apply log_series_enclosure (56 / 55) (36037011 / 2000000000) (5630783 / 312500000) 8
  all_goals norm_num [Finset.sum_range_succ]

theorem buchstab_grid_23_integral : ((8860453293 / 500000000000) : ℝ) ≤
    (∫ t in ((87 / 32) : ℝ)..(11 / 4), buchstab t) ∧
    (∫ t in ((87 / 32) : ℝ)..(11 / 4), buchstab t) ≤ (17722145819 / 1000000000000) := by
  apply buchstab_integral_enclosure (87 / 32) (11 / 4) (8860453293 / 500000000000) (17722145819 / 1000000000000) (2707986409 / 5000000000) (541597283 / 1000000000) (57143479 / 5000000000) (114286959 / 10000000000) (36037011 / 2000000000) (5630783 / 312500000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [show ((87 / 32) : ℝ) - 1 = (55 / 32) by norm_num] using buchstab_grid_23_qa
  · simpa only [show ((11 / 4) : ℝ) / (87 / 32) = (88 / 87) by norm_num] using buchstab_grid_23_qr
  · simpa only [show (((11 / 4) : ℝ) - 1) / ((87 / 32) - 1) = (56 / 55) by norm_num] using buchstab_grid_23_qs
  · norm_num
  · norm_num

end
end Erdos421
