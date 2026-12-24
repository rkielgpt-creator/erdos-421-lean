module

public import Erdos421.BuchstabCertifiedValues


@[expose] public section

/-! Jia Lemma 20(i). A certified value and integral inequalities give
the lower bound on a full unit interval; the proved induction propagates it. -/

namespace Erdos421
noncomputable section
open Set MeasureTheory

theorem buchstab_window_lower (a u b c : ℝ) (ha : 1 ≤ a) (hu : a + 1 ≤ u)
    (hbase : b ≤ buchstab (a + 1))
    (hforcing : ∀ t ∈ Icc a (u - 1), c ≤ buchstab t) :
    (a + 1) * b + (u - 1 - a) * c ≤ u * buchstab u := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ u - 1 by linarith)
    intervalIntegrable_const (continuous_buchstab.intervalIntegrable a (u - 1)) hforcing
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [buchstab_window_integral a u ha hu]
  exact add_le_add (mul_le_mul_of_nonneg_left hbase (by linarith)) h

theorem buchstab_three_anchor_lower (u : ℝ) (hlo : 3 ≤ u) (hhi : u ≤ 111 / 32) :
    701 / 1250 ≤ buchstab u := by
  have h := buchstab_window_upper (u - 1) (111 / 32) (buchstab u) (701 / 1250)
    (by linarith) (by linarith) (by simp)
    (fun t ht => buchstab_two_anchor_upper t (by linarith [ht.1]) (by linarith [ht.2]))
  simp only [sub_add_cancel] at h
  have hb := buchstab_anchor_lower
  nlinarith

theorem buchstab_lower_05607 (u : ℝ) (hu : 79 / 32 ≤ u) : 5607 / 10000 ≤ buchstab u := by
  have h := buchstab_bounds_propagate (79 / 32) (5607 / 10000) 1 (by norm_num) (fun t ht => by
    refine ⟨?_, (buchstab_bounds t (by linarith [ht.1])).2⟩
    by_cases h : t ≤ 3
    · exact buchstab_anchor_three_lower t ht.1 h
    · have hb := buchstab_three_anchor_lower t (le_of_not_ge h) (by linarith [ht.2])
      linarith) u hu
  exact h.1

theorem buchstab_jia_lemma20_i (u : ℝ) (hu : 247 / 100 ≤ u) :
    5607 / 10000 ≤ buchstab u := buchstab_lower_05607 u (by linarith)

end
end Erdos421
