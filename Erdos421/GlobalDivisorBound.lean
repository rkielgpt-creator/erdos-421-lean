module

public import Erdos421.GlobalPrimeSum


@[expose] public section

/-! Accumulation of local prime-power divisibility into a logarithmic lower
bound. The final statement has the degree dependence of CCDN Proposition 3.2.6.
Its local valuation hypotheses are explicit; no geometric estimate is postulated. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

theorem sum_prime_power_divisors_le_log (S : Finset ℕ) (E : ℕ → ℕ) (D : ℕ)
    (hD : D ≠ 0) (hprime : ∀ p ∈ S, p.Prime) (hdiv : ∀ p ∈ S, p ^ E p ∣ D) :
    (∑ p ∈ S, (E p : ℝ) * Real.log p) ≤ Real.log D := by
  have hlocal (p : ℕ) (hp : p ∈ S) :
      (E p : ℝ) * Real.log p ≤ (D.factorization p : ℝ) * Real.log p := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    exact_mod_cast ((hprime p hp).pow_dvd_iff_le_factorization hD).mp (hdiv p hp)
  apply (sum_le_sum hlocal).trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (subset_union_left : S ⊆ S ∪ D.factorization.support) (fun p _ _ => by positivity))
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro p _ hp
  simp [Finsupp.notMem_support_iff.mp hp]

theorem sum_int_prime_power_divisors_le_log (S : Finset ℕ) (E : ℕ → ℕ) (D : ℤ)
    (hD : D ≠ 0) (hprime : ∀ p ∈ S, p.Prime) (hdiv : ∀ p ∈ S, (p : ℤ) ^ E p ∣ D) :
    (∑ p ∈ S, (E p : ℝ) * Real.log p) ≤ Real.log (D.natAbs : ℝ) := by
  apply sum_prime_power_divisors_le_log S E D.natAbs (by simpa using hD) hprime
  intro p hp
  apply Int.natCast_dvd.mp
  simpa only [Nat.cast_pow] using hdiv p hp

theorem goodPrimeLogSum_le (z s : ℕ) (bad : Finset ℕ) :
    (∑ p ∈ goodPrimes z s bad, Real.log p) ≤ 2 * s := by
  apply le_trans _ (primeLogSum_le_two_mul s)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => Real.log_natCast_nonneg p)

theorem global_log_divisor_bound (z s : ℕ) (bad : Finset ℕ) (hz : 1 ≤ z) (hzs : z ≤ s)
    (c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (D : ℤ) (hD : D ≠ 0) (E : ℕ → ℕ)
    (hdiv : ∀ p ∈ goodPrimes z s bad, (p : ℤ) ^ E p ∣ D)
    (hval : ∀ p ∈ goodPrimes z s bad,
      (s : ℝ) ^ 2 / (2 * ((p : ℝ) + c * Real.sqrt p)) - κ * s ≤ E p) :
    (s : ℝ) ^ 2 / 2 * (Real.log s - Real.log z - badPrimeWeight bad -
      2 * mertensFirstConstant - 16 * c / Real.sqrt z - 4 * κ) ≤
        Real.log (D.natAbs : ℝ) := by
  have hlocal (p : ℕ) (hp : p ∈ goodPrimes z s bad) :
      (s : ℝ) ^ 2 / 2 * (Real.log p / ((p : ℝ) + c * Real.sqrt p)) -
        (κ * s) * Real.log p ≤ (E p : ℝ) * Real.log p := by
    have h := mul_le_mul_of_nonneg_right (hval p hp) (Real.log_natCast_nonneg p)
    rw [div_mul_eq_div_div] at h
    convert h using 1; ring
  have hsum := sum_le_sum hlocal
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hdivsum := sum_int_prime_power_divisors_le_log (goodPrimes z s bad) E D hD
    (fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1) hdiv
  have hprime := mul_le_mul_of_nonneg_left (goodPrimeSum_lower z s bad hz hzs c hc)
    (by positivity : 0 ≤ (s : ℝ) ^ 2 / 2)
  have herror := mul_le_mul_of_nonneg_left (goodPrimeLogSum_le z s bad)
    (mul_nonneg hκ (Nat.cast_nonneg s))
  nlinarith

theorem sqrt_degree_threshold (d : ℕ) :
    (d : ℝ) ^ 2 ≤ Real.sqrt ((27 * d ^ 4 : ℕ) : ℝ) := by
  have h : ((d : ℝ) ^ 2) ^ 2 ≤ ((27 * d ^ 4 : ℕ) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg ((d : ℝ) ^ 2)]
  have hs := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (sq_nonneg _)] at hs

theorem log_degree_threshold (d : ℕ) (hd : 1 ≤ d) :
    Real.log ((27 * d ^ 4 : ℕ) : ℝ) = Real.log 27 + 4 * Real.log d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  push_cast
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hd0), Real.log_pow]
  norm_num

theorem global_log_divisor_degree_bound (d s : ℕ) (bad : Finset ℕ)
    (hd : 1 ≤ d) (hs : 1 ≤ s) (c₀ κ : ℝ) (hc : 0 ≤ c₀) (hκ : 0 ≤ κ)
    (D : ℤ) (hD : D ≠ 0) (E : ℕ → ℕ)
    (hdiv : ∀ p ∈ goodPrimes (27 * d ^ 4) s bad, (p : ℤ) ^ E p ∣ D)
    (hval : ∀ p ∈ goodPrimes (27 * d ^ 4) s bad,
      (s : ℝ) ^ 2 / (2 * ((p : ℝ) + (c₀ * d ^ 2) * Real.sqrt p)) - κ * s ≤ E p) :
    (s : ℝ) ^ 2 / 2 * (Real.log s - 4 * Real.log d - badPrimeWeight bad -
      (Real.log 27 + 2 * mertensFirstConstant + 16 * c₀ + 4 * κ)) ≤
        Real.log (D.natAbs : ℝ) := by
  have hz : 1 ≤ 27 * d ^ 4 := Nat.mul_pos (by decide) (pow_pos hd _)
  have hlog := log_degree_threshold d hd
  by_cases hzs : 27 * d ^ 4 ≤ s
  · have h := global_log_divisor_bound (27 * d ^ 4) s bad hz hzs (c₀ * d ^ 2) κ
      (by positivity) hκ D hD E hdiv hval
    have hz0 : (0 : ℝ) < (27 * d ^ 4 : ℕ) := by exact_mod_cast (Nat.zero_lt_of_lt hz)
    have htail : (c₀ * (d : ℝ) ^ 2) / Real.sqrt ((27 * d ^ 4 : ℕ) : ℝ) ≤ c₀ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hz0)]
      exact mul_le_mul_of_nonneg_left (sqrt_degree_threshold d) hc
    rw [hlog] at h
    have heq : 16 * (c₀ * (d : ℝ) ^ 2) / Real.sqrt ((27 * d ^ 4 : ℕ) : ℝ) =
        16 * ((c₀ * (d : ℝ) ^ 2) / Real.sqrt ((27 * d ^ 4 : ℕ) : ℝ)) := by ring
    rw [heq] at h
    nlinarith [mul_nonneg (sq_nonneg (s : ℝ)) (sub_nonneg.mpr htail)]
  · have hs0 : (0 : ℝ) < s := by exact_mod_cast (Nat.zero_lt_of_lt hs)
    have hlogs : Real.log (s : ℝ) ≤ Real.log ((27 * d ^ 4 : ℕ) : ℝ) :=
      Real.log_le_log hs0 (by exact_mod_cast (le_of_not_ge hzs))
    rw [hlog] at hlogs
    have hb := badPrimeWeight_nonneg bad
    have hm := mertensFirstConstant_pos
    have hneg : Real.log s - 4 * Real.log d - badPrimeWeight bad -
        (Real.log 27 + 2 * mertensFirstConstant + 16 * c₀ + 4 * κ) ≤ 0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans
      (Real.log_natCast_nonneg D.natAbs)

end
end Erdos421
