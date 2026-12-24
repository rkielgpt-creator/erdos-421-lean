module

public import Erdos421.BuchstabBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring


@[expose] public section

/-! The delay differential equation and explicit first interval formula
for the constructed Buchstab function. -/

namespace Erdos421
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

theorem buchstab_two_three (u : ℝ) (hlo : 2 ≤ u) (hhi : u ≤ 3) :
    buchstab u = (1 + Real.log (u - 1)) / u := by
  rw [buchstab_integral_equation u hlo]
  have h : (∫ t in (1 : ℝ)..(u - 1), buchstab t) = ∫ t in (1 : ℝ)..(u - 1), 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show 1 ≤ u - 1 by linarith)] at ht
    exact buchstab_initial t ht.1 (by linarith [ht.2])
  rw [h, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

theorem buchstab_hasDerivAt (u : ℝ) (hu : 2 < u) :
    HasDerivAt buchstab ((buchstab (u - 1) - buchstab u) / u) u := by
  have hi : HasDerivAt (fun v => 1 + ∫ t in (1 : ℝ)..(v - 1), buchstab t)
      (buchstab (u - 1)) u := by
    simpa only [mul_one, Function.comp_def, id_eq] using
      ((continuous_buchstab.integral_hasStrictDerivAt 1 (u - 1)).hasDerivAt.comp u
        ((hasDerivAt_id u).sub_const 1)).const_add 1
  have hdiv := hi.div (hasDerivAt_id u) (by linarith : u ≠ 0)
  simp only [id_eq] at hdiv
  have heq : (buchstab (u - 1) * u -
      (1 + ∫ t in (1 : ℝ)..(u - 1), buchstab t) * 1) / u ^ 2 =
      (buchstab (u - 1) - buchstab u) / u := by
    rw [← buchstab_mul_integral_equation u hu.le]
    field_simp <;> ring
  rw [heq] at hdiv
  apply hdiv.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hu] with v hv
  exact buchstab_integral_equation v hv.le

theorem buchstab_delay_derivative (u : ℝ) (hu : 2 < u) :
    HasDerivAt (fun v => v * buchstab v) (buchstab (u - 1)) u := by
  convert (hasDerivAt_id u).mul (buchstab_hasDerivAt u hu) using 1
  · funext v
    rfl
  · simp only [id_eq, one_mul]
    field_simp [show u ≠ 0 by linarith] <;> ring

theorem buchstab_deriv_bound (u L U : ℝ) (hu : 2 < u)
    (hu_bounds : L ≤ buchstab u ∧ buchstab u ≤ U)
    (hprev_bounds : L ≤ buchstab (u - 1) ∧ buchstab (u - 1) ≤ U) :
    |deriv buchstab u| ≤ (U - L) / u := by
  rw [(buchstab_hasDerivAt u hu).deriv, abs_div, abs_of_pos (by linarith : 0 < u)]
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ u)
  exact abs_le.mpr ⟨by linarith [hu_bounds.2, hprev_bounds.1],
    by linarith [hu_bounds.1, hprev_bounds.2]⟩

theorem buchstab_deriv_le_quarter (u : ℝ) (hu : 2 < u) : |deriv buchstab u| ≤ 1 / 4 := by
  apply (buchstab_deriv_bound u (1 / 2) 1 hu (buchstab_bounds u (by linarith))
    (buchstab_bounds (u - 1) (by linarith))).trans
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  linarith

end
end Erdos421
