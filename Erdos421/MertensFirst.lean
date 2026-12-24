module

public import Erdos421.PrimePowerCorrection
public import Mathlib.Data.Nat.Prime.Factorial


@[expose] public section

/-! An elementary proof of Mertens' first theorem at integer endpoints.
No prime number theorem, zeta estimate, Jia theorem, or CCDN bound is assumed. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

theorem primeFactors_factorial (N : ℕ) : N.factorial.primeFactors = primesUpTo N := by
  ext p
  rw [Nat.mem_primeFactors, mem_primesUpTo]
  exact and_congr_right fun hp => ⟨fun h => hp.dvd_factorial.mp h.1,
    fun h => ⟨hp.dvd_factorial.mpr h, Nat.factorial_ne_zero N⟩⟩

theorem log_factorial_eq_prime_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ primesUpTo N, (multiplicity p N.factorial : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    primeFactors_factorial]
  apply sum_congr rfl
  intro p hp
  rw [Nat.factorization_def _ (mem_primesUpTo.mp hp).1]

theorem factorial_valuation_real_lower (N p : ℕ) (hp : p.Prime) :
    (N : ℝ) / p - 1 ≤ (multiplicity p N.factorial : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiv : (p : ℝ) * (N / p : ℕ) + (N % p : ℕ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N p
  have hmod : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt N hp.pos
  have hval : ((N / p : ℕ) : ℝ) ≤ (multiplicity p N.factorial : ℝ) :=
    Nat.cast_le.mpr (factorial_valuation_lower N p hp)
  rw [sub_le_iff_le_add, div_le_iff₀ hp0]
  nlinarith

theorem primeReciprocalLogSum_upper (N : ℕ) (hN : 1 ≤ N) :
    primeReciprocalLogSum N ≤ Real.log N + 2 := by
  have hlocal (p : ℕ) (hp : p ∈ primesUpTo N) :
      (N : ℝ) * (Real.log p / p) - Real.log p ≤
        (multiplicity p N.factorial : ℝ) * Real.log p := by
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt.le)
    have h := mul_le_mul_of_nonneg_right
      (factorial_valuation_real_lower N p (mem_primesUpTo.mp hp).1) hlog
    convert h using 1; ring
  have hs := sum_le_sum hlocal
  rw [sum_sub_distrib, ← mul_sum, ← log_factorial_eq_prime_sum] at hs
  change (N : ℝ) * primeReciprocalLogSum N - primeLogSum N ≤ _ at hs
  have hf := log_factorial_le N
  have hp := primeLogSum_le_two_mul N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  nlinarith

theorem primeReciprocalLogSum_lower (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 1 - primePowerCorrectionConstant ≤ primeReciprocalLogSum N := by
  have hlocal (p : ℕ) (hp : p ∈ primesUpTo N) :
      (multiplicity p N.factorial : ℝ) * Real.log p ≤
        (N : ℝ) * (Real.log p / p) + N * primePowerCorrection p := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1.le
    have h := mul_le_mul_of_nonneg_right
      (factorial_valuation_upper N p (mem_primesUpTo.mp hp).1) hlog
    apply h.trans_eq
    dsimp [primePowerCorrection]
    have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hp10 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    field_simp [hp0, hp10]; ring
  have hs := sum_le_sum hlocal
  rw [← log_factorial_eq_prime_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  change Real.log (N.factorial : ℝ) ≤ (N : ℝ) * primeReciprocalLogSum N +
    N * ∑ p ∈ primesUpTo N, primePowerCorrection p at hs
  have hc := primePowerCorrection_sum_le (primesUpTo N)
  have hf := log_factorial_ge N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  nlinarith

def mertensFirstConstant : ℝ := 3 + primePowerCorrectionConstant

theorem mertensFirstConstant_pos : 0 < mertensFirstConstant := by
  dsimp [mertensFirstConstant]
  linarith [primePowerCorrectionConstant_nonneg]

theorem mertens_first_bound (N : ℕ) (hN : 1 ≤ N) :
    |primeReciprocalLogSum N - Real.log N| ≤ mertensFirstConstant := by
  rw [abs_le]
  dsimp [mertensFirstConstant]
  have hlow := primeReciprocalLogSum_lower N hN
  have hupp := primeReciprocalLogSum_upper N hN
  have hc := primePowerCorrectionConstant_nonneg
  constructor <;> linarith

end
end Erdos421
