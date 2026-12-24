module

public import Erdos421.MertensFirst
public import Erdos421.PrimeTailEstimate


@[expose] public section

/-! The prime-sum part of CCDN Proposition 3.2.6. The denominator correction
and removal of exceptional primes are proved explicitly. The geometric
valuation estimate to which this arithmetic is applied is a separate task. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

def goodPrimes (z s : ℕ) (bad : Finset ℕ) : Finset ℕ :=
  (primesUpTo s).filter (fun p => z < p ∧ p ∉ bad)

def badPrimeWeight (bad : Finset ℕ) : ℝ :=
  ∑ p ∈ bad, Real.log p / p

theorem prime_log_div_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) / p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (Nat.cast_nonneg _)

theorem badPrimeWeight_nonneg (bad : Finset ℕ) : 0 ≤ badPrimeWeight bad :=
  sum_nonneg (fun p _ => prime_log_div_nonneg p)

theorem primeReciprocalLogSum_interval (z s : ℕ) (hzs : z ≤ s) :
    (∑ p ∈ (primesUpTo s).filter (z < ·), Real.log p / p) =
      primeReciprocalLogSum s - primeReciprocalLogSum z := by
  have hset : primesUpTo s = primesUpTo z ∪ (primesUpTo s).filter (z < ·) := by
    ext p
    simp only [mem_union, mem_filter, mem_primesUpTo]
    by_cases hp : p.Prime
    · simp only [hp, true_and]
      omega
    · simp [hp]
  have hdis : Disjoint (primesUpTo z) ((primesUpTo s).filter (z < ·)) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_primesUpTo.mp hp).2) (mem_filter.mp hq).2
  unfold primeReciprocalLogSum
  conv_rhs => rw [hset, sum_union hdis]
  ring

theorem goodPrimeWeight_lower (z s : ℕ) (bad : Finset ℕ) (hzs : z ≤ s) :
    primeReciprocalLogSum s - primeReciprocalLogSum z - badPrimeWeight bad ≤
      ∑ p ∈ goodPrimes z s bad, Real.log p / p := by
  let interval := (primesUpTo s).filter (z < ·)
  have hset : interval = goodPrimes z s bad ∪ interval.filter (· ∈ bad) := by
    ext p
    simp only [interval, goodPrimes, mem_union, mem_filter]
    tauto
  have hdis : Disjoint (goodPrimes z s bad) (interval.filter (· ∈ bad)) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_filter.mp hp).2.2 (mem_filter.mp hq).2
  have hbad : (∑ p ∈ interval.filter (· ∈ bad), Real.log p / p) ≤ badPrimeWeight bad := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro p _ _
      exact prime_log_div_nonneg p
  have hsum : (∑ p ∈ interval, Real.log p / p) =
      (∑ p ∈ goodPrimes z s bad, Real.log p / p) +
      ∑ p ∈ interval.filter (· ∈ bad), Real.log p / p := by
    conv_lhs => rw [hset, sum_union hdis]
  rw [show (∑ p ∈ interval, Real.log p / p) =
    primeReciprocalLogSum s - primeReciprocalLogSum z from
      primeReciprocalLogSum_interval z s hzs] at hsum
  linarith

theorem sqrt_denominator_correction (p : ℝ) (hp : 0 < p) (c : ℝ) (hc : 0 ≤ c) :
    1 / p - c / (p * Real.sqrt p) ≤ 1 / (p + c * Real.sqrt p) := by
  have hr : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hs := Real.sq_sqrt hp.le
  have hd : 0 < p + c * Real.sqrt p := by positivity
  calc
    1 / p - c / (p * Real.sqrt p) ≤
        (1 / p - c / (p * Real.sqrt p)) + c ^ 2 / (p * (p + c * Real.sqrt p)) :=
      le_add_of_nonneg_right (by positivity)
    _ = 1 / (p + c * Real.sqrt p) := by
      field_simp [hp.ne', hr.ne', hd.ne']
      nlinarith [congrArg (fun t : ℝ => c * p * t) hs]

theorem corrected_prime_log_lower (p : ℕ) (hp : p.Prime) (c : ℝ) (hc : 0 ≤ c) :
    Real.log p / p - c * (Real.log p / ((p : ℝ) * Real.sqrt p)) ≤
      Real.log p / ((p : ℝ) + c * Real.sqrt p) := by
  have h := mul_le_mul_of_nonneg_left
    (sqrt_denominator_correction (p : ℝ) (by exact_mod_cast hp.pos) c hc)
    (Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le))
  convert h using 1 <;> ring

theorem goodPrimeSum_lower (z s : ℕ) (bad : Finset ℕ) (hz : 1 ≤ z) (hzs : z ≤ s)
    (c : ℝ) (hc : 0 ≤ c) :
    Real.log s - Real.log z - badPrimeWeight bad - 2 * mertensFirstConstant -
        16 * c / Real.sqrt z ≤
      ∑ p ∈ goodPrimes z s bad, Real.log p / ((p : ℝ) + c * Real.sqrt p) := by
  have hlocal (p : ℕ) (hp : p ∈ goodPrimes z s bad) :=
    corrected_prime_log_lower p (mem_primesUpTo.mp (mem_filter.mp hp).1).1 c hc
  have hsum := sum_le_sum hlocal
  rw [sum_sub_distrib, ← mul_sum] at hsum
  have htail : (∑ p ∈ goodPrimes z s bad, Real.log p / ((p : ℝ) * Real.sqrt p)) ≤
      primeSqrtTail z s := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    · intro p hp _
      have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
        (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _))
  have htail' := mul_le_mul_of_nonneg_left (htail.trans (primeSqrtTail_bound z s hz)) hc
  have hweight := goodPrimeWeight_lower z s bad hzs
  have hlow := (abs_le.mp (mertens_first_bound s (hz.trans hzs))).1
  have hupp := (abs_le.mp (mertens_first_bound z hz)).2
  have heq : c * (16 / Real.sqrt (z : ℝ)) = 16 * c / Real.sqrt z := by ring
  rw [heq] at htail'
  linarith

end
end Erdos421
