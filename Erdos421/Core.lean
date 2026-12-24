module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith


@[expose] public section

/-!
Elementary product lemmas for Ryan Kielhorn's manuscript on Erdős problem 421.
These theorems do not assert the existence or density of the manuscript's kept set.
-/

namespace Erdos421
open Finset

def product (s : Finset ℕ) : ℕ := ∏ n ∈ s, n

def Below (s t : Finset ℕ) : Prop := ∀ a ∈ s, ∀ b ∈ t, a < b

def IsBlock (A : Set ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ (∀ n ∈ s, n ∈ A) ∧
    ∀ a ∈ s, ∀ b ∈ s, ∀ n ∈ A, a ≤ n → n ≤ b → n ∈ s

theorem product_pos {s : Finset ℕ} (h : ∀ n ∈ s, 0 < n) : 0 < product s :=
  Finset.prod_pos h

theorem product_gt_one {s : Finset ℕ} (hs : s.Nonempty)
    (h : ∀ n ∈ s, 2 ≤ n) : 1 < product s := by
  have := Finset.prod_lt_prod_of_nonempty₀
    (f := fun _ : ℕ => (1 : ℕ)) (g := fun n => n)
    (fun _ _ => Nat.zero_lt_one)
    (fun n hn => by change 1 < n; have := h n hn; omega) hs
  simpa [product] using this

theorem product_le_pow {s : Finset ℕ} {x : ℕ} (h : ∀ n ∈ s, n ≤ x) :
    product s ≤ x ^ s.card := by
  calc
    product s ≤ ∏ _n ∈ s, x := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) h
    _ = x ^ s.card := by simp

theorem pow_le_product {s : Finset ℕ} {x : ℕ} (h : ∀ n ∈ s, x ≤ n) :
    x ^ s.card ≤ product s := by
  calc
    x ^ s.card = ∏ _n ∈ s, x := by simp
    _ ≤ product s := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) h

/-- Manuscript: surplus sign. The lower block has more factors. -/
theorem surplus_sign {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty)
    (hbelow : Below s t) (heq : product s = product t) : t.card < s.card := by
  by_contra h
  have hcard : s.card ≤ t.card := by omega
  let x := s.max' hs
  let y := t.min' ht
  have hxy : x < y := hbelow x (s.max'_mem hs) y (t.min'_mem ht)
  have hpos : 0 < y := lt_of_le_of_lt (Nat.zero_le x) hxy
  have hstrict : product s < product t := calc
    product s ≤ x ^ s.card := product_le_pow (fun n hn => s.le_max' n hn)
    _ < y ^ s.card := Nat.pow_lt_pow_left hxy (Finset.card_ne_zero.mpr hs)
    _ ≤ y ^ t.card := Nat.pow_le_pow_right hpos hcard
    _ ≤ product t := pow_le_product (fun n hn => t.min'_le n hn)
  omega

/-- A prime larger than every positive factor cannot divide their product. -/
theorem prime_not_dvd_product {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (h : ∀ n ∈ s, 0 < n ∧ n < p) : ¬ p ∣ product s := by
  intro hdvd
  obtain ⟨n, hn, hpn⟩ := hp.prime.exists_mem_finset_dvd hdvd
  exact (Nat.not_le_of_lt (h n hn).2) (Nat.le_of_dvd (h n hn).1 hpn)

/-- The upper block in a separated product collision has no prime element. -/
theorem upper_has_no_prime {s t : Finset ℕ} (hpos : ∀ n ∈ s, 0 < n)
    (hbelow : Below s t) (heq : product s = product t) :
    ∀ p ∈ t, ¬ p.Prime := by
  intro p hp hprime
  apply prime_not_dvd_product hprime
    (fun n hn => ⟨hpos n hn, hbelow n hn p hp⟩)
  rw [heq]
  exact Finset.dvd_prod_of_mem id hp

/-- Manuscript: prime crossing, in integer form without division by two. -/
theorem prime_crossing {s t : Finset ℕ} {p d : ℕ}
    (hp : p.Prime) (hps : p ∈ s) (hbelow : Below s t)
    (hbound : ∀ n ∈ t, n ≤ d) (heq : product s = product t) : 2 * p ≤ d := by
  have hdiv : p ∣ product t := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem id hps
  obtain ⟨n, hn, q, hq⟩ := hp.prime.exists_mem_finset_dvd hdiv
  have hlt := hbelow p hps n hn
  have hle := hbound n hn
  have hq2 : 2 ≤ q := by nlinarith [hp.pos]
  nlinarith

/-- A kept prime in a block's span is an element of the block. -/
theorem block_contains_kept_between {A : Set ℕ} {s : Finset ℕ}
    (hs : IsBlock A s) {a b p : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hp : p ∈ A) (hap : a ≤ p) (hpb : p ≤ b) : p ∈ s :=
  hs.2.2 a ha b hb p hp hap hpb

/-- The prime-free-span part of the upper-block argument. -/
theorem upper_span_has_no_kept_prime {A : Set ℕ} {s t : Finset ℕ}
    (ht : IsBlock A t) (hpos : ∀ n ∈ s, 0 < n)
    (hbelow : Below s t) (heq : product s = product t)
    {a b p : ℕ} (ha : a ∈ t) (hb : b ∈ t) (hp : p ∈ A)
    (hap : a ≤ p) (hpb : p ≤ b) : ¬ p.Prime :=
  upper_has_no_prime hpos hbelow heq p
    (block_contains_kept_between ht ha hb hp hap hpb)

/-- The geometric containment step of the region invariant. -/
theorem deleted_region_contained {A : Set ℕ} {s t u v n : ℕ}
    (hs : s ∈ A) (ht : t ∈ A)
    (hdeleted : ∀ a, u ≤ a → a ≤ v → a ∉ A)
    (hsn : s ≤ n) (hnt : n ≤ t) (hun : u ≤ n) (hnv : n ≤ v) :
    s < u ∧ v < t := by
  constructor
  · by_contra h
    exact hdeleted s (by omega) (by omega) hs
  · by_contra h
    exact hdeleted t (by omega) (by omega) ht

end Erdos421
