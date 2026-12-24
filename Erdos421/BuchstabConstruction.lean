module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega


@[expose] public section

/-! Construction of Buchstab's function by finite steps. This is the
function used in Jia, Section 7. The integral equation is proved from the
construction, rather than included as an assumed property of a function. -/

namespace Erdos421
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

def buchstabStep (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 + ∫ t in (1 : ℝ)..max 1 (u - 1), f t) / max 1 u

def buchstabApprox : ℕ → ℝ → ℝ
  | 0 => fun u => 1 / max 1 u
  | n + 1 => buchstabStep (buchstabApprox n)

theorem continuous_buchstabStep (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (buchstabStep f) := by
  have hi : Continuous (fun u => ∫ t in (1 : ℝ)..u, f t) := by
    exact continuous_iff_continuousAt.mpr
      (fun u => (hf.integral_hasStrictDerivAt 1 u).hasDerivAt.continuousAt)
  apply Continuous.div
    (continuous_const.add (hi.comp (continuous_const.max (continuous_id.sub continuous_const))))
    (continuous_const.max continuous_id)
  intro u
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))

theorem continuous_buchstabApprox (n : ℕ) : Continuous (buchstabApprox n) := by
  induction n with
  | zero =>
    exact continuous_const.div (continuous_const.max continuous_id)
      (fun u => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)))
  | succ n ih => exact continuous_buchstabStep _ ih

theorem buchstabApprox_step_stable (n : ℕ) (u : ℝ) (hu : u ≤ n + 2) :
    buchstabApprox (n + 1) u = buchstabApprox n u := by
  induction n generalizing u with
  | zero =>
    have h : max 1 (u - 1) = (1 : ℝ) := max_eq_left (by norm_num at hu; linarith)
    simp only [buchstabApprox, buchstabStep, h, intervalIntegral.integral_same, add_zero]
  | succ n ih =>
    change (1 + ∫ t in (1 : ℝ)..max 1 (u - 1), buchstabApprox (n + 1) t) / max 1 u =
      (1 + ∫ t in (1 : ℝ)..max 1 (u - 1), buchstabApprox n t) / max 1 u
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    apply ih
    rw [uIcc_of_le (le_max_left _ _)] at ht
    have hu' : u ≤ (n : ℝ) + 3 := by exact_mod_cast hu
    exact ht.2.trans (max_le (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      (by linarith))

theorem buchstabApprox_stable (n m : ℕ) (hnm : n ≤ m) (u : ℝ) (hu : u ≤ n + 2) :
    buchstabApprox m u = buchstabApprox n u := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [buchstabApprox_step_stable m u (hu.trans (by exact_mod_cast Nat.add_le_add_right h 2))]
      exact ih h
    · have hn : n = m + 1 := by omega
      subst n
      rfl

def buchstab (u : ℝ) : ℝ := buchstabApprox ⌈u⌉₊ u

theorem buchstab_eq_approx (n : ℕ) (u : ℝ) (hu : u ≤ n + 2) :
    buchstab u = buchstabApprox n u := by
  have hc : u ≤ (⌈u⌉₊ : ℝ) + 2 := (Nat.le_ceil u).trans (by linarith)
  have h₁ := buchstabApprox_stable n (max n ⌈u⌉₊) (le_max_left _ _) u hu
  have h₂ := buchstabApprox_stable ⌈u⌉₊ (max n ⌈u⌉₊) (le_max_right _ _) u hc
  exact h₂.symm.trans h₁

theorem continuous_buchstab : Continuous buchstab := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n : ℕ := ⌈u⌉₊
  have hu : u < (n : ℝ) + 2 := lt_of_le_of_lt (Nat.le_ceil u) (by linarith)
  apply (continuous_buchstabApprox n).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu] with v hv
  exact buchstab_eq_approx n v hv.le

theorem buchstab_initial (u : ℝ) (hlo : 1 ≤ u) (hhi : u ≤ 2) : buchstab u = 1 / u := by
  rw [buchstab_eq_approx 0 u (by simpa using hhi)]
  simp only [buchstabApprox, max_eq_right hlo]

theorem buchstab_integral_equation (u : ℝ) (hu : 2 ≤ u) :
    buchstab u = (1 + ∫ t in (1 : ℝ)..(u - 1), buchstab t) / u := by
  let n : ℕ := ⌈u⌉₊
  have hn : u ≤ (n : ℝ) := Nat.le_ceil u
  rw [buchstab_eq_approx (n + 1) u (by push_cast; linarith)]
  change buchstabStep (buchstabApprox n) u = _
  rw [buchstabStep, max_eq_right (show 1 ≤ u - 1 by linarith),
    max_eq_right (show 1 ≤ u by linarith)]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (show 1 ≤ u - 1 by linarith)] at ht
  exact (buchstab_eq_approx n t (by linarith [ht.2])).symm

theorem buchstab_two : buchstab 2 = 1 / 2 := buchstab_initial 2 (by norm_num) le_rfl

theorem buchstab_mul_integral_equation (u : ℝ) (hu : 2 ≤ u) :
    u * buchstab u = 1 + ∫ t in (1 : ℝ)..(u - 1), buchstab t := by
  rw [buchstab_integral_equation u hu]
  exact mul_div_cancel₀ _ (by linarith : u ≠ 0)

end
end Erdos421
