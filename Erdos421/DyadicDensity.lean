module

public import Erdos421.Statement
public import Mathlib.Analysis.SpecificLimits.Basic


@[expose] public section

namespace Erdos421
open Finset Filter Topology

theorem dyadic_ratio_zero_of_shells (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n)
    (hshell : Tendsto (fun k : ℕ => (D (2 ^ (k + 1)) - D (2 ^ k)) / (2 : ℝ) ^ (k + 1))
      atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => D (2 ^ k) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun k => ha.trans_le (div_nonneg (hD _) (by positivity)))
  · intro ε hε
    have hevent := hshell.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by linarith))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hevent
    have hbound : ∀ k, K ≤ k → D (2 ^ k) ≤ D (2 ^ K) + (ε / 2) * (2 : ℝ) ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hp : 0 ≤ (ε / 2) * (2 : ℝ) ^ K := by positivity
        linarith
      | succ k hk ih =>
        have hinc := (div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity)).mp (hK k hk)
        simp only [pow_succ] at hinc ⊢
        linarith
    have hconst : Tendsto (fun k : ℕ => D (2 ^ K) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop K,
      hconst.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith))] with k hk hsmall
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hb := (div_le_div_of_nonneg_right (hbound k hk) hpow.le)
    have hdiv : (D (2 ^ K) + ε / 2 * (2 : ℝ) ^ k) / (2 : ℝ) ^ k =
        D (2 ^ K) / (2 : ℝ) ^ k + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hpow)]
    rw [hdiv] at hb
    linarith

/-- Monotonicity transfers a zero density limit from powers of two to all
integer cutoffs. The proof uses the first power of two strictly above a cutoff. -/
theorem ratio_zero_of_dyadic (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (hmono : Monotone D)
    (hdyadic : Tendsto (fun k : ℕ => D (2 ^ k) / (2 : ℝ) ^ k) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => D N / (N : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun N => ha.trans_le (div_nonneg (hD _) (Nat.cast_nonneg _)))
  · intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hdyadic.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith)))
    filter_upwards [eventually_ge_atTop (2 ^ K)] with N hN
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2 ^ K) hN
    have hex : ∃ k : ℕ, N < 2 ^ k := ⟨N, Nat.lt_pow_self (by norm_num : 1 < 2)⟩
    let k := Nat.find hex
    have hNk : N < 2 ^ k := Nat.find_spec hex
    have hkpos : 0 < k := by
      by_contra h
      have hk : k = 0 := by omega
      rw [hk] at hNk
      norm_num at hNk
      omega
    have hprev : 2 ^ (k - 1) ≤ N := by
      have h := Nat.find_min hex (show k - 1 < k by omega)
      omega
    have hnext : 2 ^ k ≤ 2 * N := by
      have heq : k = (k - 1) + 1 := by omega
      rw [heq, pow_succ]
      omega
    have hKk : K ≤ k := by
      by_contra h
      have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show k ≤ K by omega)
      omega
    have hsmall := (div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).mp (hK k hKk)
    have hnext' : (2 : ℝ) ^ k ≤ 2 * (N : ℝ) := by exact_mod_cast hnext
    have hDN := hmono hNk.le
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
    nlinarith

theorem ratio_zero_of_dyadic_shells (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (hmono : Monotone D)
    (hshell : Tendsto (fun k : ℕ => (D (2 ^ (k + 1)) - D (2 ^ k)) / (2 : ℝ) ^ (k + 1))
      atTop (𝓝 0)) : Tendsto (fun N : ℕ => D N / (N : ℝ)) atTop (𝓝 0) :=
  ratio_zero_of_dyadic D hD hmono (dyadic_ratio_zero_of_shells D hD hshell)

theorem countingFunction_mono (A : Set ℕ) : Monotone (countingFunction A) := by
  classical
  intro M N hMN
  apply card_le_card
  intro n hn
  obtain ⟨hnI, hnA⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hnI).1, (mem_Icc.mp hnI).2.trans hMN⟩, hnA⟩

theorem countingFunction_add_complement (A : Set ℕ) (N : ℕ) :
    countingFunction A N + countingFunction Aᶜ N = N := by
  classical
  have h := card_filter_add_card_filter_not (s := Icc 1 N) (p := fun n => n ∈ A)
  simpa only [countingFunction, Set.mem_compl_iff, Nat.card_Icc, Nat.add_sub_cancel] using h

theorem densityOne_of_complement_zero (A : Set ℕ)
    (hzero : Tendsto (fun N : ℕ => (countingFunction Aᶜ N : ℝ) / N) atTop (𝓝 0)) : DensityOne A := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  have hlim : Tendsto (fun N : ℕ => 1 - (countingFunction Aᶜ N : ℝ) / N) atTop (𝓝 1) :=
    by simpa only [sub_zero] using h
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hc : (countingFunction A N : ℝ) + (countingFunction Aᶜ N : ℝ) = N :=
    by exact_mod_cast countingFunction_add_complement A N
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [hN0]
  linarith

/-- The paper's last dyadic-summation step, for the actual counting function of
an arbitrary kept set. The shell estimate remains the hypothesis to establish. -/
theorem densityOne_of_deleted_shells (A : Set ℕ)
    (hshell : Tendsto (fun k : ℕ =>
      ((countingFunction Aᶜ (2 ^ (k + 1)) : ℝ) - countingFunction Aᶜ (2 ^ k)) /
        (2 : ℝ) ^ (k + 1)) atTop (𝓝 0)) : DensityOne A := by
  apply densityOne_of_complement_zero A
  exact ratio_zero_of_dyadic_shells (fun N => (countingFunction Aᶜ N : ℝ))
    (fun N => Nat.cast_nonneg _) (fun _ _ h => Nat.cast_le.mpr (countingFunction_mono Aᶜ h)) hshell

end Erdos421
