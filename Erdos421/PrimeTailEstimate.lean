module

public import Erdos421.PrimeLogSums
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Field


@[expose] public section

/-! The prime logarithm tail estimate used in CCDN Lemma 3.2.5. We use
fourfold intervals and the elementary Chebyshev bound. No prime number theorem
is assumed. -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

def primeSqrtTail (N M : ℕ) : ℝ :=
  ∑ p ∈ (primesUpTo M).filter (N < ·), Real.log p / ((p : ℝ) * Real.sqrt p)

theorem primeSqrtTail_nonneg (N M : ℕ) : 0 ≤ primeSqrtTail N M := by
  apply sum_nonneg
  intro p hp
  have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _))

theorem primeSqrtTail_mono (N : ℕ) {M L : ℕ} (hML : M ≤ L) :
    primeSqrtTail N M ≤ primeSqrtTail N L := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpM, hpN⟩ := mem_filter.mp hp
    obtain ⟨hprime, hbound⟩ := mem_primesUpTo.mp hpM
    exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hprime, hbound.trans hML⟩, hpN⟩
  · intro p hp _
    have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
      (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _))

theorem primeSqrtTail_split (N M L : ℕ) (hNM : N ≤ M) (hML : M ≤ L) :
    primeSqrtTail N L = primeSqrtTail N M + primeSqrtTail M L := by
  have hsets : ((primesUpTo L).filter (N < ·)) =
      ((primesUpTo M).filter (N < ·)) ∪ ((primesUpTo L).filter (M < ·)) := by
    ext p
    simp only [mem_union, mem_filter, mem_primesUpTo]
    by_cases hp : p.Prime
    · simp only [hp, true_and]
      omega
    · simp [hp]
  have hdis : Disjoint ((primesUpTo M).filter (N < ·)) ((primesUpTo L).filter (M < ·)) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hm := (mem_primesUpTo.mp (mem_filter.mp hp).1).2
    have hlt := (mem_filter.mp hq).2
    omega
  unfold primeSqrtTail
  rw [hsets, sum_union hdis]

theorem primeSqrtTail_fourfold (N : ℕ) (hN : 1 ≤ N) :
    primeSqrtTail N (4 * N) ≤ 8 / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
  have hterm (p : ℕ) (hp : p ∈ (primesUpTo (4 * N)).filter (N < ·)) :
      Real.log p / ((p : ℝ) * Real.sqrt p) ≤
        Real.log p / ((N : ℝ) * Real.sqrt N) := by
    have hpN : (N : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.le
    have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    apply div_le_div_of_nonneg_left
      (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)) (mul_pos hN0 hsqrt)
    exact mul_le_mul hpN (Real.sqrt_le_sqrt hpN) (Real.sqrt_nonneg _) (by positivity)
  have h := sum_le_sum hterm
  rw [← sum_div] at h
  have hsub : (∑ p ∈ (primesUpTo (4 * N)).filter (N < ·), Real.log p) ≤
      primeLogSum (4 * N) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt.le)
  apply h.trans
  apply (div_le_div_of_nonneg_right (hsub.trans (primeLogSum_le_two_mul (4 * N)))
    (mul_nonneg hN0.le hsqrt.le)).trans_eq
  push_cast
  field_simp; ring

theorem sqrt_four_pow_mul (k N : ℕ) :
    Real.sqrt ((4 ^ k * N : ℕ) : ℝ) = (2 : ℝ) ^ k * Real.sqrt N := by
  push_cast
  have hpow : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem primeSqrtTail_four_pow (N k : ℕ) (hN : 1 ≤ N) :
    primeSqrtTail N (4 ^ k * N) ≤
      (8 / Real.sqrt N) * ∑ i ∈ range k, (1 / 2 : ℝ) ^ i := by
  induction k with
  | zero =>
    have he : (primesUpTo N).filter (N < ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hlt
      exact (not_lt_of_ge (mem_primesUpTo.mp hp).2) hlt
    simp [primeSqrtTail, he]
  | succ k ih =>
    have hpos : 1 ≤ 4 ^ k * N := Nat.mul_pos (by positivity) hN
    have hNM : N ≤ 4 ^ k * N := by
      nlinarith [Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4 : ℕ)) k)]
    have hML : 4 ^ k * N ≤ 4 ^ (k + 1) * N := by
      rw [pow_succ]
      nlinarith
    rw [primeSqrtTail_split N (4 ^ k * N) _ hNM hML, sum_range_succ, mul_add]
    apply add_le_add ih
    have h := primeSqrtTail_fourfold (4 ^ k * N) hpos
    have heq : 4 ^ (k + 1) * N = 4 * (4 ^ k * N) := by ring
    rw [heq]
    rw [sqrt_four_pow_mul] at h
    apply h.trans_eq
    rw [div_pow]
    field_simp; ring

theorem primeSqrtTail_bound (N M : ℕ) (hN : 1 ≤ N) :
    primeSqrtTail N M ≤ 16 / Real.sqrt N := by
  have hM : M ≤ 4 ^ M * N := by
    have hpow : M < 4 ^ M := Nat.lt_pow_self (by norm_num : 1 < (4 : ℕ))
    nlinarith
  apply (primeSqrtTail_mono N hM).trans
  apply (primeSqrtTail_four_pow N M hN).trans
  have hsum : (∑ i ∈ range M, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h := hgeo.summable.sum_le_tsum (range M)
      (fun i _ => by positivity)
    rw [hgeo.tsum_eq] at h
    norm_num at h ⊢
    exact h
  have h := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8 / Real.sqrt (N : ℝ))
  exact h.trans_eq (by ring)

def primeSqrtTailTerm (N p : ℕ) : ℝ :=
  if p.Prime ∧ N < p then Real.log p / ((p : ℝ) * Real.sqrt p) else 0

theorem primeSqrtTailTerm_nonneg (N p : ℕ) : 0 ≤ primeSqrtTailTerm N p := by
  unfold primeSqrtTailTerm
  split_ifs with hp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le))
      (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _))
  · rfl

theorem primeSqrtTailTerm_sum_le (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) :
    ∑ p ∈ S, primeSqrtTailTerm N p ≤ 16 / Real.sqrt N := by
  classical
  rw [show (∑ p ∈ S, primeSqrtTailTerm N p) =
      ∑ p ∈ S.filter (fun p => p.Prime ∧ N < p),
        Real.log p / ((p : ℝ) * Real.sqrt p) by simp [primeSqrtTailTerm, sum_filter]]
  apply le_trans _ (primeSqrtTail_bound N (S.sup id) hN)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpS, hprime, hNp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hprime, le_sup (f := id) hpS⟩, hNp⟩
  · intro p hp _
    have hprime := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
      (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _))

theorem summable_primeSqrtTailTerm (N : ℕ) (hN : 1 ≤ N) :
    Summable (primeSqrtTailTerm N) :=
  summable_of_sum_le (primeSqrtTailTerm_nonneg N) (primeSqrtTailTerm_sum_le N hN)

theorem primeSqrtTail_tsum_bound (N : ℕ) (hN : 1 ≤ N) :
    ∑' p, primeSqrtTailTerm N p ≤ 16 / Real.sqrt N :=
  (summable_primeSqrtTailTerm N hN).tsum_le_of_sum_le (primeSqrtTailTerm_sum_le N hN)

end
end Erdos421
