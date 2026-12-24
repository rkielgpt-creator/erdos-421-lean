module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega


@[expose] public section

/-! The exact finite Buchstab sieve identity. Thresholds are real and
the convention is to remove every prime strictly below the threshold. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

def sieveRough (n : ℕ) (z : ℝ) : Prop := n = 1 ∨ z ≤ (n.minFac : ℝ)

def siftedSet (A : Finset ℕ) (z : ℝ) : Finset ℕ := A.filter (fun n => sieveRough n z)

def sievePrimeRange (z w : ℝ) : Finset ℕ :=
  (range (⌈w⌉₊ + 1)).filter (fun p => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < w)

def leastPrimeSlice (A : Finset ℕ) (p : ℕ) : Finset ℕ := A.filter (fun n => n.minFac = p)

theorem mem_sievePrimeRange (z w : ℝ) (p : ℕ) :
    p ∈ sievePrimeRange z w ↔ p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < w := by
  rw [sievePrimeRange, mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_range.mpr ?_, h⟩
    have hle : (p : ℝ) < ⌈w⌉₊ := h.2.2.trans_le (Nat.le_ceil w)
    have hnat : p < ⌈w⌉₊ := by exact_mod_cast hle
    omega

theorem sieveRough_iff_prime_factors (n : ℕ) (z : ℝ) :
    sieveRough n z ↔ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ) := by
  constructor
  · intro h p hp hpn
    rcases h with rfl | h
    · exact (hp.not_dvd_one hpn).elim
    · exact h.trans (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpn)
  · intro h
    by_cases hn : n = 1
    · exact Or.inl hn
    · exact Or.inr (h n.minFac (Nat.minFac_prime hn) (Nat.minFac_dvd n))

theorem siftedSet_mono (A : Finset ℕ) (z w : ℝ) (hzw : z ≤ w) :
    siftedSet A w ⊆ siftedSet A z := by
  intro n hn
  obtain ⟨hA, h⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hA, h.elim Or.inl (fun h => Or.inr (hzw.trans h))⟩

theorem sieve_difference_minFac (A : Finset ℕ) (z w : ℝ) (n : ℕ)
    (hn : n ∈ siftedSet A z \ siftedSet A w) : n.minFac ∈ sievePrimeRange z w := by
  obtain ⟨hz, hw⟩ := mem_sdiff.mp hn
  obtain ⟨hA, hz⟩ := mem_filter.mp hz
  have hnot : ¬sieveRough n w := fun h => hw (mem_filter.mpr ⟨hA, h⟩)
  have hn1 : n ≠ 1 := fun h => hnot (Or.inl h)
  apply (mem_sievePrimeRange z w n.minFac).mpr
  exact ⟨Nat.minFac_prime hn1, hz.resolve_left hn1,
    lt_of_not_ge (fun h => hnot (Or.inr h))⟩

theorem sieve_difference_fiber (A : Finset ℕ) (z w : ℝ) (p : ℕ)
    (hp : p ∈ sievePrimeRange z w) :
    (siftedSet A z \ siftedSet A w).filter (fun n => n.minFac = p) = leastPrimeSlice A p := by
  obtain ⟨hprime, hzp, hpw⟩ := (mem_sievePrimeRange z w p).mp hp
  ext n
  constructor
  · intro hn
    obtain ⟨hn, hmin⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hn).1).1, hmin⟩
  · intro hn
    obtain ⟨hA, hmin⟩ := mem_filter.mp hn
    have hn1 : n ≠ 1 := by
      intro h
      rw [h, Nat.minFac_one] at hmin
      have := hprime.two_le
      omega
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA, Or.inr ?_⟩, ?_⟩, hmin⟩
    · simpa only [hmin] using hzp
    · intro hw
      have hrough := (mem_filter.mp hw).2
      have hle := hrough.resolve_left hn1
      rw [hmin] at hle
      exact not_le_of_gt hpw hle

theorem buchstab_sieve_identity_slices (A : Finset ℕ) (z w : ℝ) (hzw : z ≤ w) :
    (siftedSet A z).card = (siftedSet A w).card +
      ∑ p ∈ sievePrimeRange z w, (leastPrimeSlice A p).card := by
  have hfiber := card_eq_sum_card_fiberwise
    (f := Nat.minFac) (s := siftedSet A z \ siftedSet A w) (t := sievePrimeRange z w)
    (fun n hn => sieve_difference_minFac A z w n hn)
  have heq : (∑ p ∈ sievePrimeRange z w,
      ((siftedSet A z \ siftedSet A w).filter (fun n => n.minFac = p)).card) =
      ∑ p ∈ sievePrimeRange z w, (leastPrimeSlice A p).card := by
    apply sum_congr rfl
    intro p hp
    rw [sieve_difference_fiber A z w p hp]
  rw [heq] at hfiber
  have hcard := card_sdiff_add_card_eq_card (siftedSet_mono A z w hzw)
  omega

end
end Erdos421
