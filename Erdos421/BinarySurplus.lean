module

public import Erdos421.Cancellation
public import Mathlib.NumberTheory.Padics.PadicVal.Basic


@[expose] public section

namespace Erdos421
open Finset

def binaryDigitSum (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem binaryDigitSum_le_log (n : ℕ) : binaryDigitSum n ≤ Nat.log 2 n + 1 := by
  have hsum : (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length := by
    have h := List.sum_le_card_nsmul (Nat.digits 2 n) 1 (fun x hx => by
      have := Nat.digits_lt_base (by decide : 1 < 2) hx
      omega)
    simpa using h
  by_cases hn : n = 0
  · subst n
    simp [binaryDigitSum]
  · simpa [binaryDigitSum, Nat.length_digits 2 n (by decide) hn] using hsum

theorem binaryDigitSum_le_log_of_le {n N : ℕ} (hn : n ≤ N) :
    binaryDigitSum n ≤ Nat.log 2 N + 1 :=
  (binaryDigitSum_le_log n).trans (Nat.add_le_add_right (Nat.log_mono_right hn) 1)

theorem legendre_two (n : ℕ) :
    (multiplicity 2 n.factorial : ℤ) = (n : ℤ) - (binaryDigitSum n : ℤ) := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) (by decide : Nat.Prime 2)
  have hle := Nat.digit_sum_le 2 n
  norm_num at h
  rw [h, Nat.cast_sub hle]
  rfl

theorem interval_factorial {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1).factorial * segment id a b = (b - 1).factorial := by
  have hb : 1 ≤ b := ha.trans hab
  have hstart : (∏ n ∈ Ico 1 a, n) = (a - 1).factorial := by
    simpa only [Nat.sub_add_cancel ha] using Finset.prod_Ico_id_eq_factorial (a - 1)
  have hend : (∏ n ∈ Ico 1 b, n) = (b - 1).factorial := by
    simpa only [Nat.sub_add_cancel hb] using Finset.prod_Ico_id_eq_factorial (b - 1)
  simpa [segment, hstart, hend] using Finset.prod_Ico_consecutive id ha hab

theorem interval_product_pos {a b : ℕ} (ha : 1 ≤ a) :
    0 < segment id a b := by
  apply Finset.prod_pos
  intro n hn
  have := (Finset.mem_Ico.mp hn).1
  change 0 < n
  omega

/-- Exact valuation of a half-open ordinary interval. -/
theorem interval_valuation_two {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (multiplicity 2 (segment id a b) : ℤ) =
      ((b - a : ℕ) : ℤ) - (binaryDigitSum (b - 1) : ℤ) +
        (binaryDigitSum (a - 1) : ℤ) := by
  have heq := congrArg (fun n => (multiplicity 2 n : ℤ)) (interval_factorial ha hab)
  rw [Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.ne_of_gt (interval_product_pos (b := b) ha)),
    Nat.cast_add, legendre_two, legendre_two] at heq
  simp only [Nat.cast_sub ha, Nat.cast_sub (ha.trans hab), Nat.cast_one] at heq
  rw [Nat.cast_sub hab]
  linarith

theorem valuation_two_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < f i) :
    (multiplicity 2 (∏ i ∈ s, f i) : ℤ) = ∑ i ∈ s, (multiplicity 2 (f i) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := (hpos a (by simp)).ne'
    have hs : ∀ i ∈ s, 0 < f i := fun i hi => hpos i (by simp [hi])
    rw [Finset.prod_insert ha, Nat.multiplicity_mul hfa (Finset.prod_pos hs).ne',
      Nat.cast_add, ih hs, Finset.sum_insert ha]

/-- Manuscript: binary surplus identity for an arbitrary finite family of ordinary runs.
    Run endpoints are half-open; the upper run is [c,d). -/
theorem binary_surplus_identity {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (ha : ∀ i ∈ s, 1 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i)
    {c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (heq : (∏ i ∈ s, segment id (a i) (b i)) = segment id c d) :
    (∑ i ∈ s, ((b i - a i : ℕ) : ℤ)) - ((d - c : ℕ) : ℤ) =
      (∑ i ∈ s, (binaryDigitSum (b i - 1) : ℤ)) -
      (∑ i ∈ s, (binaryDigitSum (a i - 1) : ℤ)) -
      (binaryDigitSum (d - 1) : ℤ) + (binaryDigitSum (c - 1) : ℤ) := by
  have hv := congrArg (fun n => (multiplicity 2 n : ℤ)) heq
  rw [valuation_two_prod s (fun i => segment id (a i) (b i))
      (fun i hi => interval_product_pos (b := b i) (ha i hi)),
    interval_valuation_two hc hcd] at hv
  have hs : (∑ i ∈ s, (multiplicity 2 (segment id (a i) (b i)) : ℤ)) =
      ∑ i ∈ s, (((b i - a i : ℕ) : ℤ) - (binaryDigitSum (b i - 1) : ℤ) +
        (binaryDigitSum (a i - 1) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact interval_valuation_two (ha i hi) (hab i hi)
  rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hv
  linarith

end Erdos421
