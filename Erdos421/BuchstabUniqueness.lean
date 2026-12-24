module

public import Erdos421.BuchstabSharpBounds


@[expose] public section

/-! Uniqueness identifies the constructed function with the continuous
solution of the equations used to define it in Jia's source paper. -/

namespace Erdos421
noncomputable section
open Set MeasureTheory

theorem buchstab_unique_integral (f : ℝ → ℝ)
    (hinit : ∀ u, 1 ≤ u → u ≤ 2 → f u = 1 / u)
    (heq : ∀ u, 2 ≤ u → f u = (1 + ∫ t in (1 : ℝ)..(u - 1), f t) / u) :
    ∀ u, 1 ≤ u → f u = buchstab u := by
  have happrox (n : ℕ) : ∀ u : ℝ, 1 ≤ u → u ≤ n + 2 → f u = buchstabApprox n u := by
    induction n with
    | zero =>
      intro u hu hu'
      rw [hinit u hu (by simpa using hu')]
      simp only [buchstabApprox, max_eq_right hu]
    | succ n ih =>
      intro u hu hu'
      by_cases h : u ≤ 2
      · rw [buchstabApprox_stable 0 (n + 1) (Nat.zero_le _) u (by simpa using h), hinit u hu h]
        simp only [buchstabApprox, max_eq_right hu]
      · rw [heq u (le_of_not_ge h)]
        change (1 + ∫ t in (1 : ℝ)..(u - 1), f t) / u =
          (1 + ∫ t in (1 : ℝ)..max 1 (u - 1), buchstabApprox n t) / max 1 u
        rw [max_eq_right hu, max_eq_right (show 1 ≤ u - 1 by linarith)]
        congr 2
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (show 1 ≤ u - 1 by linarith)] at ht
        apply ih t ht.1
        push_cast at hu'
        linarith [ht.2]
  intro u hu
  exact happrox ⌈u⌉₊ u hu ((Nat.le_ceil u).trans (by linarith))

theorem buchstab_unique_differential (f : ℝ → ℝ) (hf : Continuous f)
    (hinit : ∀ u, 1 ≤ u → u ≤ 2 → f u = 1 / u)
    (hderiv : ∀ u, 2 < u → HasDerivAt (fun v => v * f v) (f (u - 1)) u) :
    ∀ u, 1 ≤ u → f u = buchstab u := by
  apply buchstab_unique_integral f hinit
  intro u hu
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (continuous_id.mul hf).continuousOn (fun t ht => hderiv t ht.1)
    ((hf.comp (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) 2 u)
  simp only [Pi.mul_apply, id_eq] at h
  rw [intervalIntegral.integral_comp_sub_right f 1, hinit 2 (by norm_num) le_rfl] at h
  norm_num at h
  apply (eq_div_iff (by linarith : u ≠ 0)).mpr
  linarith

theorem jia_lemma20_of_differential_equation (f : ℝ → ℝ) (hf : Continuous f)
    (hinit : ∀ u, 1 ≤ u → u ≤ 2 → f u = 1 / u)
    (hderiv : ∀ u, 2 < u → HasDerivAt (fun v => v * f v) (f (u - 1)) u) :
    (∀ u : ℝ, 247 / 100 ≤ u → 5607 / 10000 ≤ f u) ∧
    (∀ u : ℝ, 3 ≤ u → f u ≤ 1411 / 2500) ∧
    (∀ u : ℝ, 4 ≤ u → 1403 / 2500 ≤ f u ∧ f u ≤ 5617 / 10000) := by
  have heq := buchstab_unique_differential f hf hinit hderiv
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [heq u (by linarith)]
    exact buchstab_jia_lemma20_i u hu
  · intro u hu
    rw [heq u (by linarith)]
    exact buchstab_jia_lemma20_ii u hu
  · intro u hu
    rw [heq u (by linarith)]
    exact buchstab_jia_lemma20_iii u hu

end
end Erdos421
