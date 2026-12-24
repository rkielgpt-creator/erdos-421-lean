module

public import Erdos421.BuchstabGridData0
public import Erdos421.BuchstabGridData1
public import Erdos421.BuchstabGridData2
public import Erdos421.BuchstabGridData3


@[expose] public section

namespace Erdos421
noncomputable section
open MeasureTheory Finset

theorem buchstab_grid_sum_8 : ((262279 / 2000000) : ℝ) ≤ (∫ t in (2 : ℝ)..(9 / 4), buchstab t) ∧
    (∫ t in (2 : ℝ)..(9 / 4), buchstab t) ≤ (262341 / 2000000) := by
  have h0 := buchstab_grid_0_integral
  have h1 := buchstab_grid_1_integral
  have h2 := buchstab_grid_2_integral
  have h3 := buchstab_grid_3_integral
  have h4 := buchstab_grid_4_integral
  have h5 := buchstab_grid_5_integral
  have h6 := buchstab_grid_6_integral
  have h7 := buchstab_grid_7_integral
  have hlo := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0.1 h1.1) h2.1) h3.1) h4.1) h5.1) h6.1) h7.1)
  have hhi := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0.2 h1.2) h2.2) h3.2) h4.2) h5.2) h6.2) h7.2)
  have heq := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (2 : ℝ) + i / 32) (n := 8)
    (fun i _ => continuous_buchstab.intervalIntegrable (μ := volume) _ _)
  norm_num [Finset.sum_range_succ] at heq
  norm_num at hlo hhi
  constructor <;> linarith only [heq, hlo, hhi]

theorem buchstab_grid_sum_15 : ((1260917 / 5000000) : ℝ) ≤ (∫ t in (2 : ℝ)..(79 / 32), buchstab t) ∧
    (∫ t in (2 : ℝ)..(79 / 32), buchstab t) ≤ (252231 / 1000000) := by
  have h0 := buchstab_grid_0_integral
  have h1 := buchstab_grid_1_integral
  have h2 := buchstab_grid_2_integral
  have h3 := buchstab_grid_3_integral
  have h4 := buchstab_grid_4_integral
  have h5 := buchstab_grid_5_integral
  have h6 := buchstab_grid_6_integral
  have h7 := buchstab_grid_7_integral
  have h8 := buchstab_grid_8_integral
  have h9 := buchstab_grid_9_integral
  have h10 := buchstab_grid_10_integral
  have h11 := buchstab_grid_11_integral
  have h12 := buchstab_grid_12_integral
  have h13 := buchstab_grid_13_integral
  have h14 := buchstab_grid_14_integral
  have hlo := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0.1 h1.1) h2.1) h3.1) h4.1) h5.1) h6.1) h7.1) h8.1) h9.1) h10.1) h11.1) h12.1) h13.1) h14.1)
  have hhi := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0.2 h1.2) h2.2) h3.2) h4.2) h5.2) h6.2) h7.2) h8.2) h9.2) h10.2) h11.2) h12.2) h13.2) h14.2)
  have heq := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (2 : ℝ) + i / 32) (n := 15)
    (fun i _ => continuous_buchstab.intervalIntegrable (μ := volume) _ _)
  norm_num [Finset.sum_range_succ] at heq
  norm_num at hlo hhi
  constructor <;> linarith only [heq, hlo, hhi]

theorem buchstab_grid_sum_32 : ((5526513 / 10000000) : ℝ) ≤ (∫ t in (2 : ℝ)..3, buchstab t) ∧
    (∫ t in (2 : ℝ)..3, buchstab t) ≤ (5527207 / 10000000) := by
  have h0 := buchstab_grid_0_integral
  have h1 := buchstab_grid_1_integral
  have h2 := buchstab_grid_2_integral
  have h3 := buchstab_grid_3_integral
  have h4 := buchstab_grid_4_integral
  have h5 := buchstab_grid_5_integral
  have h6 := buchstab_grid_6_integral
  have h7 := buchstab_grid_7_integral
  have h8 := buchstab_grid_8_integral
  have h9 := buchstab_grid_9_integral
  have h10 := buchstab_grid_10_integral
  have h11 := buchstab_grid_11_integral
  have h12 := buchstab_grid_12_integral
  have h13 := buchstab_grid_13_integral
  have h14 := buchstab_grid_14_integral
  have h15 := buchstab_grid_15_integral
  have h16 := buchstab_grid_16_integral
  have h17 := buchstab_grid_17_integral
  have h18 := buchstab_grid_18_integral
  have h19 := buchstab_grid_19_integral
  have h20 := buchstab_grid_20_integral
  have h21 := buchstab_grid_21_integral
  have h22 := buchstab_grid_22_integral
  have h23 := buchstab_grid_23_integral
  have h24 := buchstab_grid_24_integral
  have h25 := buchstab_grid_25_integral
  have h26 := buchstab_grid_26_integral
  have h27 := buchstab_grid_27_integral
  have h28 := buchstab_grid_28_integral
  have h29 := buchstab_grid_29_integral
  have h30 := buchstab_grid_30_integral
  have h31 := buchstab_grid_31_integral
  have hlo := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0.1 h1.1) h2.1) h3.1) h4.1) h5.1) h6.1) h7.1) h8.1) h9.1) h10.1) h11.1) h12.1) h13.1) h14.1) h15.1) h16.1) h17.1) h18.1) h19.1) h20.1) h21.1) h22.1) h23.1) h24.1) h25.1) h26.1) h27.1) h28.1) h29.1) h30.1) h31.1)
  have hhi := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0.2 h1.2) h2.2) h3.2) h4.2) h5.2) h6.2) h7.2) h8.2) h9.2) h10.2) h11.2) h12.2) h13.2) h14.2) h15.2) h16.2) h17.2) h18.2) h19.2) h20.2) h21.2) h22.2) h23.2) h24.2) h25.2) h26.2) h27.2) h28.2) h29.2) h30.2) h31.2)
  have heq := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (2 : ℝ) + i / 32) (n := 32)
    (fun i _ => continuous_buchstab.intervalIntegrable (μ := volume) _ _)
  norm_num [Finset.sum_range_succ] at heq
  norm_num at hlo hhi
  constructor <;> linarith only [heq, hlo, hhi]

end
end Erdos421
