module

public import Erdos421.Localization
public import Erdos421.ScaleEstimates


@[expose] public section

namespace Erdos421
open Finset Filter Topology

/-- The seed hypothesis of the paper, with its real buffered cutoff. -/
def BufferedSeed (P : SweepParameters) (N : ℕ) (M : ℝ) : Prop :=
  ∀ Z : ℕ, 1 ≤ Z → (Z : ℝ) ≤ (N : ℝ) / 2 + 200 * ellReal N →
    (primaryCount P Z : ℝ) ≤ M * (Z : ℝ) ^ (9 / 10 : ℝ)

theorem eventually_interval_log_budget :
    ∀ᶠ N : ℕ in atTop,
      ellReal N * ((Nat.log 2 N : ℝ) + 1) ≤ (N : ℝ) ^ (3 / 16 : ℝ) / 64 := by
  have ha : manuscriptTheta < (3 / 16 : ℝ) := by norm_num [manuscriptTheta]
  have h₁ := (power_log_ratio_tendsto_zero 1 ha).const_mul (2 / Real.log 2)
  have h₀ := (power_log_ratio_tendsto_zero 0 ha).const_mul 2
  have h := (h₁.add h₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [mul_zero, add_zero] at h
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with N hN hsmall
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnorm : (2 / Real.log 2) * ((N : ℝ) ^ manuscriptTheta * (Real.log N) ^ 1 /
      (N : ℝ) ^ (3 / 16 : ℝ)) + 2 * ((N : ℝ) ^ manuscriptTheta * (Real.log N) ^ 0 /
      (N : ℝ) ^ (3 / 16 : ℝ)) =
      ellReal N * (Real.log N / Real.log 2 + 1) / (N : ℝ) ^ (3 / 16 : ℝ) := by
    unfold ellReal
    simp only [pow_one, pow_zero]
    ring
  change (2 / Real.log 2) * ((N : ℝ) ^ manuscriptTheta * (Real.log N) ^ 1 /
      (N : ℝ) ^ (3 / 16 : ℝ)) + 2 * ((N : ℝ) ^ manuscriptTheta * (Real.log N) ^ 0 /
      (N : ℝ) ^ (3 / 16 : ℝ)) < 1 / 64 at hsmall
  rw [hnorm] at hsmall
  have hmul := (div_lt_iff₀ (Real.rpow_pos_of_pos hn (3 / 16))).mp hsmall
  have hlog := mul_le_mul_of_nonneg_left (add_le_add_right (natLog_le_realLog N) 1)
    (ellReal_pos hn).le
  linarith

/-- Uniform deleted-prime estimate under the actual primary-count seed. The
threshold depends on `M`, and not on the starting cutoff. -/
theorem eventually_deleted_primes_under_seed (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ x : ℕ in atTop, ∀ n₀ : ℕ,
      LocalScales (manuscriptParameters n₀) →
      (primaryCount (manuscriptParameters n₀) (manuscriptBuffer x) : ℝ) ≤
        M * (manuscriptBuffer x : ℝ) ^ (9 / 10 : ℝ) →
      ((finalDeletedPrimes (manuscriptParameters n₀) x).card : ℝ) ≤
        (x : ℝ) ^ (15 / 16 : ℝ) / 64 := by
  have h := (connector_ceiling_power_saving (by norm_num : (0 : ℝ) < 3 / 80)).const_mul (2 * M)
  simp only [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1, eventually_manuscriptBuffer_bounds,
    h.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with x hx hbuf hsmall
  intro n₀ hP hseed
  have hxp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have htwo : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (9 / 10 : ℝ) ≤ 1)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (manuscriptBuffer x))
    (show (manuscriptBuffer x : ℝ) ≤ 2 * (x : ℝ) by exact_mod_cast hbuf.2.2)
    (by norm_num : (0 : ℝ) ≤ 9 / 10)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hxp.le] at hpow
  have hpnonneg : (0 : ℝ) ≤ (x : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg hxp.le _
  have hH : (primaryCount (manuscriptParameters n₀) (manuscriptBuffer x) : ℝ) ≤
      2 * M * (x : ℝ) ^ (9 / 10 : ℝ) := by
    have hh := hseed.trans (mul_le_mul_of_nonneg_left hpow hM)
    have hmul := mul_le_mul_of_nonneg_left htwo (mul_nonneg hM hpnonneg)
    nlinarith
  have hcharge := final_deleted_primes_buffered_bound (manuscriptParameters n₀) hP x
    (manuscriptBuffer x) (by simpa [manuscriptParameters] using manuscriptBuffer_lower x)
  have hcharge' : ((finalDeletedPrimes (manuscriptParameters n₀) x).card : ℝ) ≤
      (primaryCount (manuscriptParameters n₀) (manuscriptBuffer x) : ℝ) *
        (⌈lambdaReal (2 * (x : ℝ))⌉₊ : ℝ) := by
    simpa only [manuscriptParameters, Nat.cast_mul, Nat.cast_ofNat] using
      (show ((finalDeletedPrimes (manuscriptParameters n₀) x).card : ℝ) ≤
        ((primaryCount (manuscriptParameters n₀) (manuscriptBuffer x) : ℝ) *
          (⌈(manuscriptParameters n₀).connectorScale (2 * x)⌉₊ : ℝ)) by exact_mod_cast hcharge)
  have hsmall' : 2 * M * (⌈lambdaReal (2 * (x : ℝ))⌉₊ : ℝ) <
      (x : ℝ) ^ (3 / 80 : ℝ) / 64 := by
    have := (div_lt_iff₀ (Real.rpow_pos_of_pos hxp (3 / 80))).mp
      (show (2 * M * (⌈lambdaReal (2 * (x : ℝ))⌉₊ : ℝ)) / (x : ℝ) ^ (3 / 80 : ℝ) < 1 / 64 from
        by simpa only [mul_div_assoc] using hsmall)
    linarith
  calc
    _ ≤ (2 * M * (x : ℝ) ^ (9 / 10 : ℝ)) * (⌈lambdaReal (2 * (x : ℝ))⌉₊ : ℝ) :=
      hcharge'.trans (mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _))
    _ = (x : ℝ) ^ (9 / 10 : ℝ) * (2 * M * (⌈lambdaReal (2 * (x : ℝ))⌉₊ : ℝ)) := by ring
    _ ≤ (x : ℝ) ^ (9 / 10 : ℝ) * ((x : ℝ) ^ (3 / 80 : ℝ) / 64) :=
      mul_le_mul_of_nonneg_left hsmall'.le hpnonneg
    _ = (x : ℝ) ^ (15 / 16 : ℝ) / 64 := by
      rw [← mul_div_assoc, ← Real.rpow_add hxp]
      norm_num

/-- The uniform numerical localization inequality under the paper's buffered
seed, conditional on Jia at exponent `1/16`. -/
theorem eventually_uniform_localization_inequality (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ x m d : ℕ,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      x ≤ N → d ≤ N → (N : ℝ) ^ (1 / 5 : ℝ) < x →
      (x : ℝ) ≤ (N : ℝ) / 2 + ellReal N → (m : ℝ) ≤ ellReal N →
      m * (Nat.log 2 d + 1) + (finalDeletedPrimes (manuscriptParameters n₀) x).card <
        (primesUpperHalf x).card := by
  have hπ := eventually_prime_supply_of_jia (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1) hJ
  simp only [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num] at hπ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (eventually_manuscriptBuffer_bounds.and
      ((eventually_deleted_primes_under_seed M hM).and hπ)))
  have hlarge : ∀ᶠ N : ℕ in atTop, (X₀ : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop X₀
  filter_upwards [eventually_ge_atTop 1, eventually_interval_log_budget, hlarge] with N hN hbudget hlarge
  intro n₀ x m d hP hseed hxN hdN hNx hxhalf hm
  have hXx : X₀ ≤ x := Nat.cast_le.mp (hlarge.trans hNx.le)
  obtain ⟨hx1, hbuf, hdel, hπx⟩ := hX₀ x hXx
  have hxp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hnp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hZ1 : 1 ≤ manuscriptBuffer x := hx1.trans hbuf.1
  have hZN : (manuscriptBuffer x : ℝ) ≤ (N : ℝ) / 2 + 200 * ellReal N := by
    have hell := ellReal_nat_mono hxN
    have hepos := ellReal_pos hnp
    linarith [hbuf.2.1]
  have hdelx := hdel n₀ hP (hseed _ hZ1 hZN)
  have hlog : (Nat.log 2 d : ℝ) + 1 ≤ (Nat.log 2 N : ℝ) + 1 :=
    by have h : (Nat.log 2 d : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast Nat.log_mono_right hdN
       linarith
  have hmB : (m : ℝ) * ((Nat.log 2 d : ℝ) + 1) ≤ (N : ℝ) ^ (3 / 16 : ℝ) / 64 := by
    apply le_trans _ hbudget
    exact mul_le_mul hm hlog (by positivity) (ellReal_pos hnp).le
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hnp.le (1 / 5)) hNx.le
    (by norm_num : (0 : ℝ) ≤ 15 / 16)
  rw [← Real.rpow_mul hnp.le] at hpower
  norm_num at hpower
  have hstrict : (m : ℝ) * ((Nat.log 2 d : ℝ) + 1) +
      ((finalDeletedPrimes (manuscriptParameters n₀) x).card : ℝ) < (primesUpperHalf x).card := by
    have hp := Real.rpow_pos_of_pos hxp (15 / 16)
    linarith
  exact_mod_cast hstrict

/-- Uniform localization of a final lower block in a short-upper-interval
certificate. The analytic Jia input and buffered seed remain explicit. -/
theorem eventually_localization_under_seed (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ : ℕ, ∀ B : Finset ℕ,
      ∀ hB : IsBlock (sweepFinal (manuscriptParameters n₀)) B, ∀ c d : ℕ,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      B.max' hB.1 ≤ N → d ≤ N → (N : ℝ) ^ (1 / 5 : ℝ) < B.max' hB.1 →
      (B.max' hB.1 : ℝ) ≤ (N : ℝ) / 2 + ellReal N →
      ((d + 1 - c : ℕ) : ℝ) ≤ ellReal N → product B = product (Icc c d) →
      (B.max' hB.1 : ℝ) / 2 < B.min' hB.1 := by
  filter_upwards [eventually_uniform_localization_inequality M hM hJ] with N hN
  intro n₀ B hB c d hP hseed hxN hdN hNx hxhalf hm heq
  exact localization_of_prime_surplus (manuscriptParameters n₀) hP hB heq
    (hN n₀ (B.max' hB.1) (d + 1 - c) d hP hseed hxN hdN hNx hxhalf hm)

end Erdos421
