module

public import Erdos421.BufferedPrimeAccounting
public import Erdos421.PrimeSupply
public import Erdos421.FinalCollisions
public import Mathlib.Data.Nat.Log


@[expose] public section

namespace Erdos421
open Finset

/-- A product bound controls the number of lower factors directly; no separate
prime-factor multiplicity argument is needed for localization. -/
theorem collision_lower_card_log_bound {B C : Finset ℕ} {d : ℕ}
    (hB : ∀ n ∈ B, 2 ≤ n) (hC : ∀ n ∈ C, n ≤ d)
    (heq : product B = product C) : B.card ≤ C.card * (Nat.log 2 d + 1) := by
  have hprod := (pow_le_product hB).trans (heq ▸ product_le_pow hC)
  have hd : d ≤ 2 ^ (Nat.log 2 d + 1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d).le
  have hp := hprod.trans (Nat.pow_le_pow_left hd C.card)
  rw [← pow_mul] at hp
  have hk := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hp
  simpa only [Nat.mul_comm] using hk

/-- If the lower block starts below `x/2`, it must contain every surviving prime
in the upper half of its span. -/
theorem final_block_prime_supply_bound (P : SweepParameters)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B)
    (hlow : B.min' hB.1 ≤ B.max' hB.1 / 2) :
    (primesUpperHalf (B.max' hB.1)).card ≤ B.card + (finalDeletedPrimes P (B.max' hB.1)).card := by
  classical
  let x := B.max' hB.1
  let a := B.min' hB.1
  have ha : a ∈ B := B.min'_mem hB.1
  have hx : x ∈ B := B.max'_mem hB.1
  have hstart : P.start ≤ a := (hB.2.1 a ha 0).1
  have hsub : primesUpperHalf x ⊆ B ∪ finalDeletedPrimes P x := by
    intro p hp
    obtain ⟨hpI, hprime⟩ := mem_filter.mp hp
    obtain ⟨hxp, hpx⟩ := mem_Ioc.mp hpI
    have hap : a ≤ p := by omega
    by_cases hkept : p ∈ sweepFinal P
    · exact mem_union_left _ (hB.2.2 a ha x hx p hkept hap hpx)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hstart.trans hap, hpx⟩, hprime, hkept⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- Pointwise localization for a final lower block in a certificate. All missing
asymptotics are isolated in the explicit numerical prime-surplus inequality. -/
theorem localization_of_prime_surplus (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d : ℕ}
    (heq : product B = product (Icc c d))
    (hsupply : (d + 1 - c) * (Nat.log 2 d + 1) + (finalDeletedPrimes P (B.max' hB.1)).card <
      (primesUpperHalf (B.max' hB.1)).card) :
    (B.max' hB.1 : ℝ) / 2 < B.min' hB.1 := by
  have hB2 : ∀ n ∈ B, 2 ≤ n := by
    intro n hn
    exact (show 2 ≤ P.start by have := hP.start_three; omega).trans (hB.2.1 n hn 0).1
  have hk := collision_lower_card_log_bound hB2
    (fun n (hn : n ∈ Icc c d) => (mem_Icc.mp hn).2) heq
  simp only [Nat.card_Icc] at hk
  have hmin : B.max' hB.1 / 2 < B.min' hB.1 := by
    by_contra h
    have := final_block_prime_supply_bound P hB (by omega)
    omega
  have htwice : B.max' hB.1 < 2 * B.min' hB.1 := by omega
  have hreal : (B.max' hB.1 : ℝ) < 2 * B.min' hB.1 := by exact_mod_cast htwice
  linarith

/-- The same localization criterion expressed in terms of the actual primary
count and the precise buffer from connector accounting. -/
theorem localization_of_buffered_primary_bound (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d Z : ℕ}
    (heq : product B = product (Icc c d))
    (hZ : (B.max' hB.1 : ℝ) + P.gapScale (2 * B.max' hB.1) +
      P.connectorScale (2 * B.max' hB.1) ≤ Z)
    (hsupply : (d + 1 - c) * (Nat.log 2 d + 1) +
      primaryCount P Z * ⌈P.connectorScale (2 * B.max' hB.1)⌉₊ <
        (primesUpperHalf (B.max' hB.1)).card) :
    (B.max' hB.1 : ℝ) / 2 < B.min' hB.1 := by
  apply localization_of_prime_surplus P hP hB heq
  have := final_deleted_primes_buffered_bound P hP (B.max' hB.1) Z hZ
  omega

end Erdos421
