module

public import Erdos421.BuchstabDifferential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv


@[expose] public section

/-! Certified rational logarithm estimates and analytic majorants used
in Jia's Buchstab bounds. Every numerical inequality is proved in Lean. -/

namespace Erdos421
noncomputable section
open Finset Set

theorem log_tangent_bound (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ Real.log a + x / a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  linarith

theorem log_two_upper : Real.log 2 ≤ 13863 / 20000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by norm_num [abs_div]) 20
  norm_num [Finset.sum_range_succ, Real.log_div, abs_div] at h
  linarith [(abs_le.mp h).1]

theorem log_three_halves_upper : Real.log (3 / 2) ≤ 811 / 2000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ)) (by norm_num [abs_div]) 12
  have heq : Real.log (1 - (1 / 3 : ℝ)) = -Real.log (3 / 2) := by
    rw [show (1 - (1 / 3 : ℝ)) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [heq] at h
  norm_num [Finset.sum_range_succ, abs_div] at h
  linarith [(abs_le.mp h).1]

theorem log_five_quarters_upper : Real.log (5 / 4) ≤ 4463 / 20000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 5 : ℝ)) (by norm_num [abs_div]) 8
  have heq : Real.log (1 - (1 / 5 : ℝ)) = -Real.log (5 / 4) := by
    rw [show (1 - (1 / 5 : ℝ)) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
  rw [heq] at h
  norm_num [Finset.sum_range_succ, abs_div] at h
  linarith [(abs_le.mp h).1]

theorem log_inverse_05672_upper : Real.log (1250 / 709) ≤ 709 / 1250 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (541 / 1250 : ℝ)) (by norm_num [abs_div]) 12
  have heq : Real.log (1 - (541 / 1250 : ℝ)) = -Real.log (1250 / 709) := by
    rw [show (1 - (541 / 1250 : ℝ)) = (1250 / 709)⁻¹ by norm_num, Real.log_inv]
  rw [heq] at h
  norm_num [Finset.sum_range_succ, abs_div] at h
  linarith [(abs_le.mp h).1]

theorem buchstab_two_three_upper (u : ℝ) (hlo : 2 ≤ u) (hhi : u ≤ 3) :
    buchstab u ≤ 709 / 1250 := by
  rw [buchstab_two_three u hlo hhi]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  have h := log_tangent_bound (1250 / 709) (u - 1) (by norm_num) (by linarith)
  have hb := log_inverse_05672_upper
  norm_num at h
  linarith

theorem buchstab_upper_05672 (u : ℝ) (hu : 2 ≤ u) : buchstab u ≤ 709 / 1250 := by
  have h := buchstab_bounds_propagate 2 (1 / 2) (709 / 1250) (by norm_num)
    (fun t ht => ⟨(buchstab_bounds t (by linarith [ht.1])).1,
      buchstab_two_three_upper t ht.1 (by linarith [ht.2])⟩) u hu
  exact h.2

theorem buchstab_three_upper : buchstab 3 ≤ 112877 / 200000 := by
  rw [buchstab_two_three 3 (by norm_num) le_rfl]
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num]
  have h := log_two_upper
  linarith

theorem buchstab_two_five_halves_upper (u : ℝ) (hlo : 2 ≤ u) (hhi : u ≤ 5 / 2) :
    buchstab u ≤ 2811 / 5000 := by
  rw [buchstab_two_three u hlo (by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  have h := log_tangent_bound (3 / 2) (u - 1) (by norm_num) (by linarith)
  have hb := log_three_halves_upper
  norm_num at h
  linarith

theorem buchstab_two_nine_quarters_upper (u : ℝ) (hlo : 2 ≤ u) (hhi : u ≤ 9 / 4) :
    buchstab u ≤ 5437 / 10000 := by
  rw [buchstab_two_three u hlo (by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  have h := log_tangent_bound (5 / 4) (u - 1) (by norm_num) (by linarith)
  have hb := log_five_quarters_upper
  norm_num at h
  linarith

end
end Erdos421
