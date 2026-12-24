module

public import Erdos421.BuchstabConstruction


@[expose] public section

/-! Global bounds and preservation of interval bounds for Buchstab's
function. These are the induction arguments in Jia, Section 7. -/

namespace Erdos421
noncomputable section
open Set MeasureTheory

theorem buchstabApprox_bounds (n : ℕ) (u : ℝ) (hlo : 1 ≤ u) (hhi : u ≤ n + 2) :
    1 / 2 ≤ buchstabApprox n u ∧ buchstabApprox n u ≤ 1 := by
  induction n generalizing u with
  | zero =>
    norm_num only [Nat.cast_zero, zero_add] at hhi
    change 1 / 2 ≤ 1 / max 1 u ∧ 1 / max 1 u ≤ 1
    rw [max_eq_right hlo]
    constructor
    · apply (le_div_iff₀ (by linarith : 0 < u)).mpr
      linarith
    · apply (div_le_iff₀ (by linarith : 0 < u)).mpr
      linarith
  | succ n ih =>
    by_cases hu : u ≤ 2
    · have hnu : u ≤ (n : ℝ) + 2 := by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      rw [buchstabApprox_step_stable n u hnu]
      exact ih u hlo hnu
    · have hu' : 2 ≤ u := le_of_not_ge hu
      have hmax : max 1 (u - 1) = u - 1 := max_eq_right (by linarith)
      have hh : u ≤ (n : ℝ) + 3 := by push_cast at hhi; linarith
      have hint := (continuous_buchstabApprox n).intervalIntegrable (μ := volume) (1 : ℝ) (u - 1)
      have hl := intervalIntegral.integral_mono_on (show 1 ≤ u - 1 by linarith)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 1 (u - 1))
        hint (fun t ht => (ih t ht.1 (by linarith [ht.2])).1)
      have hupp := intervalIntegral.integral_mono_on (show 1 ≤ u - 1 by linarith)
        hint (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 (u - 1))
        (fun t ht => (ih t ht.1 (by linarith [ht.2])).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hl hupp
      change 1 / 2 ≤ (1 + ∫ t in (1 : ℝ)..max 1 (u - 1), buchstabApprox n t) / max 1 u ∧
        (1 + ∫ t in (1 : ℝ)..max 1 (u - 1), buchstabApprox n t) / max 1 u ≤ 1
      rw [hmax, max_eq_right hlo]
      constructor
      · apply (le_div_iff₀ (by linarith : 0 < u)).mpr
        linarith
      · apply (div_le_iff₀ (by linarith : 0 < u)).mpr
        linarith

theorem buchstab_bounds (u : ℝ) (hu : 1 ≤ u) : 1 / 2 ≤ buchstab u ∧ buchstab u ≤ 1 :=
  buchstabApprox_bounds ⌈u⌉₊ u hu ((Nat.le_ceil u).trans (by linarith))

theorem buchstab_pos (u : ℝ) (hu : 1 ≤ u) : 0 < buchstab u :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (buchstab_bounds u hu).1

theorem buchstab_window_integral (a u : ℝ) (ha : 1 ≤ a) (hu : a + 1 ≤ u) :
    u * buchstab u = (a + 1) * buchstab (a + 1) + ∫ t in a..(u - 1), buchstab t := by
  rw [buchstab_mul_integral_equation u (by linarith),
    buchstab_mul_integral_equation (a + 1) (by linarith)]
  rw [add_sub_cancel_right]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (continuous_buchstab.intervalIntegrable (μ := volume) (1 : ℝ) a)
    (continuous_buchstab.intervalIntegrable (μ := volume) a (u - 1))
  linarith

theorem buchstab_window_bounds_step (a u L U : ℝ) (ha : 1 ≤ a)
    (hu : a + 1 ≤ u) (hu' : u ≤ a + 2)
    (hseed : ∀ t ∈ Icc a (a + 1), L ≤ buchstab t ∧ buchstab t ≤ U) :
    L ≤ buchstab u ∧ buchstab u ≤ U := by
  have hbase := hseed (a + 1) ⟨by linarith, le_rfl⟩
  have hint := continuous_buchstab.intervalIntegrable (μ := volume) a (u - 1)
  have hl := intervalIntegral.integral_mono_on (show a ≤ u - 1 by linarith)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => L) volume a (u - 1))
    hint (fun t ht => (hseed t ⟨ht.1, by linarith [ht.2]⟩).1)
  have hh := intervalIntegral.integral_mono_on (show a ≤ u - 1 by linarith)
    hint (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => U) volume a (u - 1))
    (fun t ht => (hseed t ⟨ht.1, by linarith [ht.2]⟩).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hh
  have heq := buchstab_window_integral a u ha hu
  have hbaseL := mul_le_mul_of_nonneg_left hbase.1 (by linarith : 0 ≤ a + 1)
  have hbaseU := mul_le_mul_of_nonneg_left hbase.2 (by linarith : 0 ≤ a + 1)
  constructor <;> nlinarith

theorem buchstab_bounds_propagate (a L U : ℝ) (ha : 1 ≤ a)
    (hseed : ∀ t ∈ Icc a (a + 1), L ≤ buchstab t ∧ buchstab t ≤ U) :
    ∀ u, a ≤ u → L ≤ buchstab u ∧ buchstab u ≤ U := by
  have hsteps (n : ℕ) : ∀ u ∈ Icc a (a + n + 1), L ≤ buchstab u ∧ buchstab u ≤ U := by
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using hseed
    | succ n ih =>
      intro u hu
      by_cases h : u ≤ a + n + 1
      · exact ih u ⟨hu.1, h⟩
      · apply buchstab_window_bounds_step (a + n) u L U
          (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
          (le_of_not_ge h) (by push_cast at hu; linarith [hu.2])
        intro t ht
        exact ih t ⟨by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [ht.1], ht.2⟩
  intro u hu
  exact hsteps ⌈u - a⌉₊ u ⟨hu, by have := Nat.le_ceil (u - a); linarith⟩

end
end Erdos421
