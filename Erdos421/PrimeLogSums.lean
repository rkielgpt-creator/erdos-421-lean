module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity


@[expose] public section

/-! Elementary prime and factorial estimates for the global determinant method.
In particular, the prime logarithm sum is at most twice its endpoint, the
estimate used as Lemma 3.2.4 of CCDN. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

def primesUpTo (N : ℕ) : Finset ℕ := (range (N + 1)).filter Nat.Prime

def primeLogSum (N : ℕ) : ℝ := ∑ p ∈ primesUpTo N, Real.log p

def primeReciprocalLogSum (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, Real.log p / p

theorem mem_primesUpTo {p N : ℕ} : p ∈ primesUpTo N ↔ p.Prime ∧ p ≤ N := by
  simp only [primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

theorem primeLogSum_eq_log_primorial (N : ℕ) :
    primeLogSum N = Real.log (primorial N) := by
  rw [primeLogSum, primorial, Nat.cast_prod, Real.log_prod]
  · rfl
  · intro p hp
    exact Nat.cast_ne_zero.mpr (mem_primesUpTo.mp hp).1.ne_zero

theorem primeLogSum_nonneg (N : ℕ) : 0 ≤ primeLogSum N := by
  apply sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt.le)

theorem primeLogSum_le_two_mul (N : ℕ) : primeLogSum N ≤ 2 * N := by
  have h := Real.log_le_log (by exact_mod_cast primorial_pos N)
    (show (primorial N : ℝ) ≤ 4 ^ N by exact_mod_cast primorial_le_four_pow N)
  rw [← primeLogSum_eq_log_primorial, Real.log_pow] at h
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at hlog2 ⊢
    linarith
  exact h.trans (by nlinarith [show (0 : ℝ) ≤ N by positivity])

theorem log_factorial_le (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero N)]
    have hm : (N : ℝ) * Real.log N ≤ N * Real.log (N + 1) := by
      by_cases hn : N = 0
      · simp [hn]
      · apply mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by simp))
          (Nat.cast_nonneg N)
    push_cast
    nlinarith

theorem log_factorial_ge (N : ℕ) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hn : N = 0
    · simp [hn]
    have hnpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < N + 1) hnpos)
    rw [Real.log_div (by positivity) hnpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hnpos.le
    have heq : (N : ℝ) * ((N + 1) / N - 1) = 1 := by field_simp <;> ring
    rw [heq] at hmul
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero N)]
    push_cast
    nlinarith

theorem factorial_valuation_lower (N p : ℕ) (hp : p.Prime) :
    N / p ≤ multiplicity p N.factorial := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_mul_div_factorial N, padicValNat_factorial_mul]
  omega

theorem factorial_valuation_upper (N p : ℕ) (hp : p.Prime) :
    (multiplicity p N.factorial : ℝ) ≤ (N : ℝ) / (p - 1 : ℝ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := hp.sub_one_mul_multiplicity_factorial (n := N)
  have hle : (p - 1) * multiplicity p N.factorial ≤ N := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
  have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← mul_comm, ← hc]
  exact_mod_cast hle

end
end Erdos421
