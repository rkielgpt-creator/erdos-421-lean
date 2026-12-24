module

public import Erdos421.BuchstabLowerBound


@[expose] public section

/-! Jia Lemma 20(iii), and the full statement of Lemma 20 for the
constructed Buchstab function. No numerical or analytic hypotheses remain. -/

namespace Erdos421
noncomputable section
open Set

theorem buchstab_thirteen_quarters_twentyseven_eighths_upper (u : ℝ)
    (hlo : 13 / 4 ≤ u) (hhi : u ≤ 27 / 8) : buchstab u ≤ 5617 / 10000 := by
  have h := buchstab_window_upper (9 / 4) u (2807 / 5000) (347 / 625) (by norm_num)
    (by linarith) (by simpa only [show (9 / 4 : ℝ) + 1 = 13 / 4 by norm_num]
      using buchstab_thirteen_quarters_upper)
    (fun t ht => buchstab_two_nineteen_eighths_upper t (by linarith [ht.1]) (by linarith [ht.2]))
  norm_num at h
  nlinarith

theorem buchstab_twentyseven_eighths_upper : buchstab (27 / 8) ≤ 1403 / 2500 := by
  have h := buchstab_window_upper (9 / 4) (27 / 8) (2807 / 5000) (347 / 625) (by norm_num)
    (by norm_num) (by simpa only [show (9 / 4 : ℝ) + 1 = 13 / 4 by norm_num]
      using buchstab_thirteen_quarters_upper)
    (fun t ht => buchstab_two_nineteen_eighths_upper t (by linarith [ht.1]) (by linarith [ht.2]))
  norm_num at h
  linarith

theorem buchstab_twentyseven_eighths_seven_halves_upper (u : ℝ)
    (hlo : 27 / 8 ≤ u) (hhi : u ≤ 7 / 2) : buchstab u ≤ 5617 / 10000 := by
  have h := buchstab_window_upper (19 / 8) u (1403 / 2500) (2811 / 5000) (by norm_num)
    (by linarith) (by simpa only [show (19 / 8 : ℝ) + 1 = 27 / 8 by norm_num]
      using buchstab_twentyseven_eighths_upper)
    (fun t ht => buchstab_two_five_halves_upper t (by linarith [ht.1]) (by linarith [ht.2]))
  norm_num at h
  nlinarith

theorem buchstab_seven_halves_four_sharp_upper (u : ℝ)
    (hlo : 7 / 2 ≤ u) (hhi : u ≤ 4) : buchstab u ≤ 5617 / 10000 := by
  have h := buchstab_window_lower (u - 1) 4 (buchstab u) (5617 / 10000)
    (by linarith) (by linarith) (by simp)
    (fun t ht => buchstab_five_halves_three_lower t (by linarith [ht.1]) (by linarith [ht.2]))
  simp only [sub_add_cancel] at h
  have hb := buchstab_four_certified.2
  nlinarith

theorem buchstab_thirteen_quarters_four_upper (u : ℝ)
    (hlo : 13 / 4 ≤ u) (hhi : u ≤ 4) : buchstab u ≤ 5617 / 10000 := by
  by_cases h : u ≤ 27 / 8
  · exact buchstab_thirteen_quarters_twentyseven_eighths_upper u hlo h
  · by_cases h' : u ≤ 7 / 2
    · exact buchstab_twentyseven_eighths_seven_halves_upper u (le_of_not_ge h) h'
    · exact buchstab_seven_halves_four_sharp_upper u (le_of_not_ge h') hhi

theorem buchstab_four_seventeen_quarters_upper (u : ℝ)
    (hlo : 4 ≤ u) (hhi : u ≤ 17 / 4) : buchstab u ≤ 5617 / 10000 := by
  have h := buchstab_window_upper 3 u (1123 / 2000) (1411 / 2500) (by norm_num)
    (by linarith) (by simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using buchstab_four_certified.2)
    (fun t ht => buchstab_jia_lemma20_ii t ht.1)
  norm_num at h
  nlinarith

theorem buchstab_seventeen_quarters_five_upper (u : ℝ)
    (hlo : 17 / 4 ≤ u) (hhi : u ≤ 5) : buchstab u ≤ 5617 / 10000 := by
  have hb := buchstab_four_seventeen_quarters_upper (17 / 4) (by norm_num) le_rfl
  have h := buchstab_window_upper (13 / 4) u (5617 / 10000) (5617 / 10000) (by norm_num)
    (by linarith) (by simpa only [show (13 / 4 : ℝ) + 1 = 17 / 4 by norm_num] using hb)
    (fun t ht => buchstab_thirteen_quarters_four_upper t ht.1 (by linarith [ht.2]))
  nlinarith

theorem buchstab_four_five_lower (u : ℝ) (hlo : 4 ≤ u) (hhi : u ≤ 5) :
    1403 / 2500 ≤ buchstab u := by
  have h := buchstab_window_lower 3 u (2807 / 5000) (5607 / 10000) (by norm_num)
    (by linarith) (by simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using buchstab_four_certified.1)
    (fun t ht => buchstab_lower_05607 t (by linarith [ht.1]))
  nlinarith

theorem buchstab_jia_lemma20_iii (u : ℝ) (hu : 4 ≤ u) :
    1403 / 2500 ≤ buchstab u ∧ buchstab u ≤ 5617 / 10000 := by
  apply buchstab_bounds_propagate 4 (1403 / 2500) (5617 / 10000) (by norm_num) _ u hu
  intro t ht
  refine ⟨buchstab_four_five_lower t ht.1 (by linarith [ht.2]), ?_⟩
  by_cases h : t ≤ 17 / 4
  · exact buchstab_four_seventeen_quarters_upper t ht.1 h
  · exact buchstab_seventeen_quarters_five_upper t (le_of_not_ge h) (by linarith [ht.2])

theorem buchstab_jia_lemma20 :
    (∀ u : ℝ, 247 / 100 ≤ u → 5607 / 10000 ≤ buchstab u) ∧
    (∀ u : ℝ, 3 ≤ u → buchstab u ≤ 1411 / 2500) ∧
    (∀ u : ℝ, 4 ≤ u → 1403 / 2500 ≤ buchstab u ∧ buchstab u ≤ 5617 / 10000) :=
  ⟨buchstab_jia_lemma20_i, buchstab_jia_lemma20_ii, buchstab_jia_lemma20_iii⟩

end
end Erdos421
