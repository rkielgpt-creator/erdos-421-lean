module

public import Erdos421.GlobalDivisorBound
public import Mathlib.Algebra.Order.Floor.Semiring


@[expose] public section

/-! The arithmetic bad-prime product estimate used in CCDN Corollary 3.2.3.
The input is a nonzero integer divisible by every exceptional prime. Existence
and height control of a suitable Noether-form value are not assumed as axioms
and are not proved by this module. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

theorem badPrimeWeight_split (S : Finset ℕ) (t : ℕ) :
    badPrimeWeight S = badPrimeWeight (S.filter (· ≤ t)) +
      badPrimeWeight (S.filter (t < ·)) := by
  have hset : S = S.filter (· ≤ t) ∪ S.filter (t < ·) := by
    ext p
    simp only [mem_union, mem_filter]
    by_cases hp : p ∈ S
    · simp only [hp, true_and, true_iff]
      omega
    · simp [hp]
  have hdis : Disjoint (S.filter (· ≤ t)) (S.filter (t < ·)) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact not_lt_of_ge (mem_filter.mp hp).2 (mem_filter.mp hq).2
  unfold badPrimeWeight
  conv_lhs => rw [hset, sum_union hdis]

theorem badPrimeWeight_low (S : Finset ℕ) (z t : ℕ) (hz : 1 ≤ z) (ht : 1 ≤ t)
    (hprime : ∀ p ∈ S, p.Prime) (hzS : ∀ p ∈ S, z < p) :
    badPrimeWeight (S.filter (· ≤ t)) ≤
      max (Real.log t - Real.log z) 0 + 2 * mertensFirstConstant := by
  by_cases hzt : z ≤ t
  · have hsub : S.filter (· ≤ t) ⊆ (primesUpTo t).filter (z < ·) := by
      intro p hp
      obtain ⟨hpS, hpt⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hprime p hpS, hpt⟩, hzS p hpS⟩
    have h := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => prime_log_div_nonneg p)
    rw [primeReciprocalLogSum_interval z t hzt] at h
    have hupp := (abs_le.mp (mertens_first_bound t ht)).2
    have hlow := (abs_le.mp (mertens_first_bound z hz)).1
    have hmax := le_max_left (Real.log (t : ℝ) - Real.log z) 0
    unfold badPrimeWeight
    linarith
  · have he : S.filter (· ≤ t) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hpt
      have hzp := hzS p hp
      omega
    rw [he]
    simp only [badPrimeWeight, sum_empty]
    exact add_nonneg (le_max_right _ _)
      (mul_nonneg (by norm_num) mertensFirstConstant_pos.le)

theorem badPrimeWeight_high (S : Finset ℕ) (t D : ℕ) (ht : 1 ≤ t) (hD : D ≠ 0)
    (hprime : ∀ p ∈ S, p.Prime) (hdiv : ∀ p ∈ S, p ∣ D) :
    badPrimeWeight (S.filter (t < ·)) ≤ Real.log D / t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (Nat.zero_lt_of_lt ht)
  have hlocal (p : ℕ) (hp : p ∈ S.filter (t < ·)) :
      Real.log p / p ≤ Real.log p / t := by
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ht0
      (by exact_mod_cast (mem_filter.mp hp).2.le)
  have hsum := sum_le_sum hlocal
  rw [← sum_div] at hsum
  have hsub : (∑ p ∈ S.filter (t < ·), Real.log p) ≤ ∑ p ∈ S, Real.log p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg p)
  have hlog : (∑ p ∈ S, Real.log p) ≤ Real.log D := by
    simpa using sum_prime_power_divisors_le_log S (fun _ => 1) D hD hprime
      (by simpa using hdiv)
  exact hsum.trans (div_le_div_of_nonneg_right (hsub.trans hlog) ht0.le)

theorem badPrimeWeight_cutoff_bound (S : Finset ℕ) (z t D : ℕ)
    (hz : 1 ≤ z) (ht : 1 ≤ t) (hD : D ≠ 0)
    (hprime : ∀ p ∈ S, p.Prime) (hzS : ∀ p ∈ S, z < p) (hdiv : ∀ p ∈ S, p ∣ D) :
    badPrimeWeight S ≤ max (Real.log t - Real.log z) 0 + 2 * mertensFirstConstant +
      Real.log D / t := by
  rw [badPrimeWeight_split S t]
  exact add_le_add (badPrimeWeight_low S z t hz ht hprime hzS)
    (badPrimeWeight_high S t D ht hD hprime hdiv)

theorem exp_max_log_ratio (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.exp (max (Real.log x - Real.log y) 0) = max (x / y) 1 := by
  by_cases hxy : y ≤ x
  · have hlog := Real.log_le_log hy hxy
    rw [max_eq_left (sub_nonneg.mpr hlog), Real.exp_sub, Real.exp_log hx, Real.exp_log hy,
      max_eq_left ((one_le_div hy).mpr hxy)]
  · have hlog := Real.log_le_log hx (le_of_not_ge hxy)
    rw [max_eq_right (sub_nonpos.mpr hlog), Real.exp_zero,
      max_eq_right ((div_le_one hy).mpr (le_of_not_ge hxy))]

theorem badPrimeWeight_exp_cutoff (S : Finset ℕ) (z t D : ℕ)
    (hz : 1 ≤ z) (ht : 1 ≤ t) (hD : D ≠ 0) (hDt : Real.log D ≤ t)
    (hprime : ∀ p ∈ S, p.Prime) (hzS : ∀ p ∈ S, z < p) (hdiv : ∀ p ∈ S, p ∣ D) :
    Real.exp (badPrimeWeight S) ≤
      Real.exp (2 * mertensFirstConstant + 1) * max ((t : ℝ) / z) 1 := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (Nat.zero_lt_of_lt ht)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (Nat.zero_lt_of_lt hz)
  have hdivD : Real.log D / t ≤ 1 := (div_le_one ht0).mpr hDt
  have h := badPrimeWeight_cutoff_bound S z t D hz ht hD hprime hzS hdiv
  have hbound : badPrimeWeight S ≤
      (2 * mertensFirstConstant + 1) + max (Real.log t - Real.log z) 0 := by linarith
  have hexp := Real.exp_le_exp.mpr hbound
  rwa [Real.exp_add, exp_max_log_ratio (t : ℝ) z ht0 hz0] at hexp

theorem badPrimeWeight_exp_bound (S : Finset ℕ) (z D : ℕ)
    (hz : 1 ≤ z) (hD : D ≠ 0) (hprime : ∀ p ∈ S, p.Prime)
    (hzS : ∀ p ∈ S, z < p) (hdiv : ∀ p ∈ S, p ∣ D) :
    Real.exp (badPrimeWeight S) ≤
      (2 * Real.exp (2 * mertensFirstConstant + 1)) *
        max ((Real.log D + 1) / z) 1 := by
  let t := Nat.ceil (Real.log (D : ℝ) + 1)
  have hlog := Real.log_natCast_nonneg D
  have ht : 1 ≤ t := Nat.one_le_ceil_iff.mpr (by linarith)
  have htlow : Real.log D + 1 ≤ (t : ℝ) := Nat.le_ceil _
  have hthigh : (t : ℝ) ≤ 2 * (Real.log D + 1) := by
    have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (D : ℝ) + 1)
    change (t : ℝ) < _ at h
    linarith
  have h := badPrimeWeight_exp_cutoff S z t D hz ht hD (by linarith) hprime hzS hdiv
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (Nat.zero_lt_of_lt hz)
  have hratio : (t : ℝ) / z ≤ 2 * ((Real.log D + 1) / z) := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hthigh hz0.le
  have hmax : max ((t : ℝ) / z) 1 ≤ 2 * max ((Real.log D + 1) / z) 1 := by
    apply max_le
    · exact hratio.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · have hm := le_max_right ((Real.log (D : ℝ) + 1) / z) 1
      linarith
  apply h.trans
  have hm := mul_le_mul_of_nonneg_left hmax (Real.exp_pos (2 * mertensFirstConstant + 1)).le
  exact hm.trans_eq (by ring)

end
end Erdos421
