module

public import Erdos421.Sweep
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue


@[expose] public section

namespace Erdos421
open Filter Topology

/-- Fix ε = 1/1000, an allowed choice in the manuscript. -/
noncomputable def manuscriptTheta : ℝ := 101 / 1000

noncomputable def ellReal (x : ℝ) : ℝ := 2 * x ^ manuscriptTheta
noncomputable def lambdaReal (x : ℝ) : ℝ := 4000 * (Real.log x) ^ 2 / Real.log 2
noncomputable def windowReal (x : ℝ) : ℝ := ellReal x + 10 * lambdaReal x
noncomputable def windowDerivative (x : ℝ) : ℝ :=
  2 * manuscriptTheta * x ^ (manuscriptTheta - 1) + 80000 * (Real.log x / x) / Real.log 2

noncomputable def manuscriptParameters (n₀ : ℕ) : SweepParameters where
  start := n₀
  gapScale := fun n => ellReal n
  connectorScale := fun n => lambdaReal n
  window := fun n => windowReal n

theorem manuscriptTheta_range : 1 / 10 < manuscriptTheta ∧ manuscriptTheta < 1 / 9 := by
  norm_num [manuscriptTheta]

theorem lambdaReal_nonneg (x : ℝ) : 0 ≤ lambdaReal x := by
  unfold lambdaReal
  positivity

theorem ellReal_pos {x : ℝ} (hx : 0 < x) : 0 < ellReal x := by
  unfold ellReal
  positivity

theorem ellReal_nat_mono : Monotone (fun n : ℕ => ellReal n) := by
  intro a b hab
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab)
    (by norm_num [manuscriptTheta])

theorem lambdaReal_nat_mono : Monotone (fun n : ℕ => lambdaReal n) := by
  intro a b hab
  by_cases ha : a = 0
  · subst a
    simpa [lambdaReal] using lambdaReal_nonneg (b : ℝ)
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    have ha0 : (0 : ℝ) < a := by linarith
    have hlog := Real.log_le_log ha0 hab'
    have hloga := Real.log_nonneg ha1
    have hp : Real.log (a : ℝ) ^ 2 ≤ Real.log (b : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by norm_num)) (Real.log_nonneg (by norm_num))

theorem windowReal_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt windowReal (windowDerivative x) x := by
  have he := (Real.hasDerivAt_rpow_const (p := manuscriptTheta) (Or.inl hx.ne')).const_mul 2
  have hl := (((Real.hasDerivAt_log hx.ne').pow 2).const_mul 4000).div_const (Real.log 2)
  convert he.add (hl.const_mul 10) using 1
  · funext y
    simp only [windowReal, ellReal, lambdaReal, Pi.add_apply, Pi.pow_apply, Pi.mul_apply] <;> ring
  · simp only [windowDerivative, pow_one]
    ring

theorem rpowTheta_div_tendsto_zero :
    Tendsto (fun x : ℝ => x ^ manuscriptTheta / x) atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (y := 1 - manuscriptTheta)
    (by norm_num [manuscriptTheta] : 0 < 1 - manuscriptTheta)
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show -(1 - manuscriptTheta) = manuscriptTheta - 1 by ring,
    Real.rpow_sub hx, Real.rpow_one]

theorem windowReal_div_tendsto_zero :
    Tendsto (fun x : ℝ => windowReal x / x) atTop (𝓝 0) := by
  have he := rpowTheta_div_tendsto_zero.const_mul 2
  have hl := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h := he.add (hl.const_mul (40000 / Real.log 2))
  convert h using 1
  · ext x
    dsimp only [windowReal, ellReal, lambdaReal, id]
    ring
  · simp

theorem windowDerivative_tendsto_zero : Tendsto windowDerivative atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => x ^ (manuscriptTheta - 1)) atTop (𝓝 0) := by
    simpa only [show -(1 - manuscriptTheta) = manuscriptTheta - 1 by ring] using
      tendsto_rpow_neg_atTop (y := 1 - manuscriptTheta) (by norm_num [manuscriptTheta])
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := (he.const_mul (2 * manuscriptTheta)).add
    ((hl.const_mul 80000).div_const (Real.log 2))
  convert h using 1
  · ext x
    simp [windowDerivative, id_eq]
  · simp

/-- All sufficiently large prime cutoffs satisfy every elementary condition used
by the checked sweep and collision-elimination proofs. -/
theorem eventually_manuscript_localScales :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n₀ : ℕ, N₀ ≤ n₀ → n₀.Prime →
      LocalScales (manuscriptParameters n₀) := by
  have hsmall : ∀ᶠ x : ℝ in atTop, windowReal x / x < 1 / 2000 :=
    windowReal_div_tendsto_zero.eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hderiv : ∀ᶠ x : ℝ in atTop, windowDerivative x < 1 :=
    windowDerivative_tendsto_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hsmall.and hderiv)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max B 3)
  have hN3 : 3 ≤ N₀ := by
    have : (3 : ℝ) < N₀ := lt_of_le_of_lt (le_max_right _ _) hN₀
    exact_mod_cast this.le
  have hNB : B < N₀ := lt_of_le_of_lt (le_max_left _ _) hN₀
  have hxpos : ∀ x : ℝ, (N₀ : ℝ) ≤ x → 0 < x := by
    intro x hx
    have : (3 : ℝ) ≤ N₀ := Nat.cast_le.mpr hN3
    linarith
  have hW : ∀ x : ℝ, (N₀ : ℝ) ≤ x → windowReal x ≤ x / 2000 := by
    intro x hx
    have h := (hB x (hNB.le.trans hx)).1
    have := (div_lt_iff₀ (hxpos x hx)).mp h
    linarith
  have hmono : MonotoneOn (fun x : ℝ => x - windowReal x) (Set.Ici (N₀ : ℝ)) := by
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      exact ((hasDerivAt_id x).sub (windowReal_hasDerivAt (hxpos x hx))).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : (N₀ : ℝ) ≤ x := interior_subset hx
      have hc := (hasDerivAt_id x).sub (windowReal_hasDerivAt (hxpos x hx'))
      have hc' : HasDerivAt (fun y : ℝ => y - windowReal y) (1 - windowDerivative x) x := by
        convert hc using 1
        funext y; rfl
      rw [hc'.deriv]
      have := (hB x (hNB.le.trans hx')).2
      linarith
  refine ⟨N₀, hN3, ?_⟩
  intro n₀ hn₀ hprime
  have hn3 : 3 ≤ n₀ := hN3.trans hn₀
  have hcast : ∀ t : ℕ, n₀ ≤ t → (N₀ : ℝ) ≤ t := fun t ht => Nat.cast_le.mpr (hn₀.trans ht)
  have hepos : ∀ t : ℕ, n₀ ≤ t → 0 < ellReal t := fun t ht => ellReal_pos (hxpos t (hcast t ht))
  refine {
    start_prime := hprime
    start_three := hn3
    gap_mono := ellReal_nat_mono
    gap_pos := hepos
    connector_mono := lambdaReal_nat_mono
    connector_nonneg := fun t _ => lambdaReal_nonneg t
    window_connector := ?_
    window_gap := ?_
    cutoff_mono := ?_
    cutoff_unbounded := ?_
    gap_small := ?_
    window_small := ?_
  }
  · intro t ht
    change lambdaReal t ≤ windowReal t
    have := lambdaReal_nonneg t
    have := hepos t ht
    dsimp only [windowReal]
    linarith
  · intro t _
    change ellReal t + lambdaReal t ≤ windowReal t
    have := lambdaReal_nonneg t
    dsimp only [windowReal]
    linarith
  · intro a b hab
    apply hmono
    · exact hcast (n₀ + a) (Nat.le_add_right _ _)
    · exact hcast (n₀ + b) (Nat.le_add_right _ _)
    · exact_mod_cast Nat.add_le_add_left hab n₀
  · intro n
    refine ⟨2 * n + 1, ?_⟩
    have hw := hW (n₀ + (2 * n + 1) : ℕ) (hcast _ (Nat.le_add_right _ _))
    change (n : ℝ) < ((n₀ + (2 * n + 1) : ℕ) : ℝ) - windowReal (n₀ + (2 * n + 1) : ℕ)
    push_cast at hw ⊢
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro t ht
    have hw := hW t (hcast t ht)
    have := lambdaReal_nonneg t
    change ellReal t ≤ (t : ℝ) / 2000
    dsimp only [windowReal] at hw
    linarith
  · intro t ht
    exact hW t (hcast t ht)

end Erdos421
