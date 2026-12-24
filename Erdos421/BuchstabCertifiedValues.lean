module

public import Erdos421.BuchstabGridSums
public import Erdos421.BuchstabLogEndpoints


@[expose] public section

/-! The three finite numerical enclosures used to prove all of Jia's
Buchstab bounds. They follow from the proved integral certificates. -/

namespace Erdos421
noncomputable section

theorem buchstab_anchor_lower : (701 / 1250 : ℝ) ≤ buchstab (111 / 32) := by
  have h := buchstab_window_integral 2 (111 / 32) (by norm_num) (by norm_num)
  norm_num at h
  rw [buchstab_two_three 3 (by norm_num) le_rfl] at h
  norm_num at h
  have hi := buchstab_grid_sum_15.1
  have hl := log_two_lower
  linarith

theorem buchstab_thirteen_quarters_upper : buchstab (13 / 4) ≤ 2807 / 5000 := by
  have h := buchstab_window_integral 2 (13 / 4) (by norm_num) (by norm_num)
  norm_num at h
  rw [buchstab_two_three 3 (by norm_num) le_rfl] at h
  norm_num at h
  have hi := buchstab_grid_sum_8.2
  have hl := log_two_upper
  linarith

theorem buchstab_four_certified : (2807 / 5000 : ℝ) ≤ buchstab 4 ∧ buchstab 4 ≤ 1123 / 2000 := by
  have h := buchstab_window_integral 2 4 (by norm_num) (by norm_num)
  norm_num at h
  rw [buchstab_two_three 3 (by norm_num) le_rfl] at h
  norm_num at h
  have hi := buchstab_grid_sum_32
  have hl := log_two_lower
  have hu := log_two_upper
  constructor <;> linarith [hi.1, hi.2]

end
end Erdos421
