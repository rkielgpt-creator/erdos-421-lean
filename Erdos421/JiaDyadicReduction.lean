module

public import Erdos421.JiaRate
public import Erdos421.LongGapLimits


@[expose] public section

namespace Erdos421
noncomputable section
open Finset Filter Topology

def dyadicExceptionalNumbers (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioo N (2 * N)).filter (Exceptional θ)

/-- The local, dyadic exceptional-set consequence of Jia with logarithmic
exponent twelve. This is a proposition, not an admitted source theorem. -/
def JiaDyadicBound (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ((dyadicExceptionalNumbers θ N).card : ℝ) ≤
      C * (N : ℝ) / (Real.log N) ^ (12 : ℕ)

theorem exceptionalCount_half_recurrence (θ : ℝ) (N : ℕ) :
    exceptionalCount θ N ≤ exceptionalCount θ (N / 2) +
      (dyadicExceptionalNumbers θ (N / 2)).card + 2 := by
  classical
  have hsub : exceptionalNumbers θ N ⊆
      (exceptionalNumbers θ (N / 2) ∪ dyadicExceptionalNumbers θ (N / 2)) ∪
        {2 * (N / 2), N} := by
    intro n hn
    obtain ⟨hnI, hnE⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnI
    by_cases hlow : n ≤ N / 2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hlow⟩, hnE⟩))
    by_cases hmid : n < 2 * (N / 2)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, hmid⟩, hnE⟩))
    · apply mem_union_right
      simp only [mem_insert, mem_singleton]
      omega
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hu := card_union_le (exceptionalNumbers θ (N / 2)) (dyadicExceptionalNumbers θ (N / 2))
  have hp : ({2 * (N / 2), N} : Finset ℕ).card ≤ 2 := card_le_two
  unfold exceptionalCount
  omega

theorem eventually_dyadic_error_small {θ : ℝ} (hJ : JiaDyadicBound θ) :
    ∀ᶠ N : ℕ in atTop,
      ((dyadicExceptionalNumbers θ (N / 2)).card : ℝ) + 2 ≤ jiaRate N / 4 := by
  obtain ⟨C, hC, N₀, hN₀, hlocal⟩ := hJ
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max 6 (2 * N₀)), eventually_half_log_close,
    hlog.eventually_ge_atTop (32768 * C), eventually_jiaRate_large 16]
    with N hN hclose hlarge hrate
  have hN6 : 6 ≤ N := (le_max_left _ _).trans hN
  have hNstart : N₀ ≤ N / 2 := by have := (le_max_right 6 (2 * N₀)).trans hN; omega
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hm : (1 : ℝ) < (N / 2 : ℕ) := by exact_mod_cast (show 1 < N / 2 by omega)
  have hlogN : 0 < Real.log N := Real.log_pos hn
  have hlogM : 0 < Real.log (N / 2 : ℕ) := Real.log_pos hm
  have hp : 0 < (Real.log N) ^ (11 : ℕ) := pow_pos hlogN _
  have hq : 0 < (Real.log (N / 2 : ℕ)) ^ (12 : ℕ) := pow_pos hlogM _
  have hhalf : (1 / 2 : ℝ) * Real.log N ≤ Real.log (N / 2 : ℕ) := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.log N) hhalf 12
  rw [mul_pow] at hpow
  norm_num only [one_div, inv_pow, show (2 : ℝ) ^ (12 : ℕ) = 4096 by norm_num] at hpow
  have hcoeff : 8 * C * (Real.log N) ^ (11 : ℕ) ≤
      (Real.log (N / 2 : ℕ)) ^ (12 : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_right hlarge hp.le
    rw [pow_succ] at hpow
    nlinarith
  have hM : (N / 2 : ℕ) ≤ (N : ℝ) := by exact_mod_cast (Nat.div_le_self N 2)
  have hterm : C * (N / 2 : ℕ) / (Real.log (N / 2 : ℕ)) ^ (12 : ℕ) ≤ jiaRate N / 8 := by
    unfold jiaRate
    rw [div_div]
    apply (div_le_div_iff₀ hq (mul_pos hp (by norm_num))).mpr
    have hcN := mul_le_mul_of_nonneg_left hcoeff (by linarith : (0 : ℝ) ≤ N)
    have hMN := mul_le_mul_of_nonneg_left hM (mul_nonneg hC.le hp.le)
    nlinarith
  have hlocalN := (hlocal (N / 2) hNstart).trans hterm
  linarith

/-- Summing the local exceptional sets loses one logarithmic power.
The two endpoints omitted by the source's open intervals are included. -/
theorem jiaBound_of_dyadic {θ : ℝ} (hJ : JiaDyadicBound θ) : JiaBound θ := by
  have hconditions : ∀ᶠ N : ℕ in atTop,
      6 ≤ N ∧ jiaRate (N / 2) ≤ (3 / 4 : ℝ) * jiaRate N ∧
      ((dyadicExceptionalNumbers θ (N / 2)).card : ℝ) + 2 ≤ jiaRate N / 4 := by
    filter_upwards [eventually_ge_atTop 6, eventually_jiaRate_half_contraction,
      eventually_dyadic_error_small hJ] with N hN hhalf herr
    exact ⟨hN, hhalf, herr⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hconditions
  let M : ℝ := max 1 ((Real.log N₀) ^ (11 : ℕ))
  have hM : 1 ≤ M := le_max_left _ _
  have hbound : ∀ N : ℕ, 2 ≤ N → (exceptionalCount θ N : ℝ) ≤ M * jiaRate N := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hN2
      by_cases hsmall : N < N₀
      · exact (Nat.cast_le.mpr (exceptionalCount_le θ N)).trans
          (jiaRate_initial_bound hN2 hsmall.le)
      · have hNlarge : N₀ ≤ N := by omega
        obtain ⟨hN6, hhalf, herr⟩ := hN₀ N hNlarge
        have hi := ih (N / 2) (by omega) (by omega)
        have hrec : (exceptionalCount θ N : ℝ) ≤ (exceptionalCount θ (N / 2) : ℝ) +
            (dyadicExceptionalNumbers θ (N / 2)).card + 2 := by
          exact_mod_cast exceptionalCount_half_recurrence θ N
        have hmhalf := mul_le_mul_of_nonneg_left hhalf (by linarith : (0 : ℝ) ≤ M)
        have hrate := jiaRate_pos hN2
        have hmrate := mul_le_mul_of_nonneg_right hM hrate.le
        nlinarith
  refine ⟨11, M, by norm_num, by linarith, 2, le_rfl, ?_⟩
  intro N hN
  have hb := hbound N hN
  have heq : (Real.log N) ^ (-(11 : ℝ)) = ((Real.log N) ^ (11 : ℕ))⁻¹ := by
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    rw [Real.rpow_neg hlog]
    exact congrArg Inv.inv (Real.rpow_natCast (Real.log N) 11)
  rw [heq]
  simpa only [jiaRate, div_eq_mul_inv, mul_assoc] using hb

end
end Erdos421
