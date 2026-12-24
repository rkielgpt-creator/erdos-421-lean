module

public import Erdos421.BuchstabSieve


@[expose] public section

/-! Identification with the coprimality sieve, and the precise finite
condition under which sieving leaves exactly the primes. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

def sievePrimeProduct (z : ℝ) : ℕ := ∏ p ∈ sievePrimeRange 0 z, p

theorem sieveRough_iff_coprime (n : ℕ) (z : ℝ) :
    sieveRough n z ↔ n.Coprime (sievePrimeProduct z) := by
  rw [sieveRough_iff_prime_factors, sievePrimeProduct, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    obtain ⟨hprime, _, hpz⟩ := (mem_sievePrimeRange 0 z p).mp hp
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hdiv
    exact not_le_of_gt hpz (h p hprime hdiv)
  · intro h p hp hdiv
    by_contra hnot
    have hmem : p ∈ sievePrimeRange 0 z :=
      (mem_sievePrimeRange 0 z p).mpr ⟨hp, Nat.cast_nonneg p, lt_of_not_ge hnot⟩
    exact (hp.coprime_iff_not_dvd.mp (h p hmem).symm) hdiv

theorem siftedSet_eq_coprime_filter (A : Finset ℕ) (z : ℝ) :
    siftedSet A z = A.filter (fun n => n.Coprime (sievePrimeProduct z)) := by
  ext n
  simp only [siftedSet, mem_filter, sieveRough_iff_coprime]

theorem prime_sieveRough_iff (p : ℕ) (hp : p.Prime) (z : ℝ) :
    sieveRough p z ↔ z ≤ (p : ℝ) := by
  simp only [sieveRough, hp.ne_one, false_or, hp.minFac_eq]

theorem sieveRough_prime_of_lt_square (n : ℕ) (z : ℝ) (hn : 1 < n)
    (hz : 0 ≤ z) (hsq : (n : ℝ) < z ^ 2) (hrough : sieveRough n z) : n.Prime := by
  by_contra hnot
  have hmin : z ≤ (n.minFac : ℝ) := hrough.resolve_left (by omega)
  have hsquare : ((n.minFac : ℝ) ^ 2) ≤ (n : ℝ) := by
    exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < n) hnot
  nlinarith

theorem siftedSet_eq_primes_of_lt_square (A : Finset ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hA : ∀ n ∈ A, 1 < n ∧ z ≤ (n : ℝ) ∧ (n : ℝ) < z ^ 2) :
    siftedSet A z = A.filter Nat.Prime := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnA, hrough⟩ := mem_filter.mp hn
    obtain ⟨hn1, _, hsq⟩ := hA n hnA
    exact mem_filter.mpr ⟨hnA, sieveRough_prime_of_lt_square n z hn1 hz hsq hrough⟩
  · intro hn
    obtain ⟨hnA, hprime⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnA, (prime_sieveRough_iff n hprime z).mpr (hA n hnA).2.1⟩

end
end Erdos421
