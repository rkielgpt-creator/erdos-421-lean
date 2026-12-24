module
public import Erdos421.PortCompat

public import Erdos421.BlockRegions
public import Erdos421.BinarySurplus


@[expose] public section

namespace Erdos421
open Finset

noncomputable def valuationError (B : Finset ℕ) : ℤ :=
  (multiplicity 2 (product B) : ℤ) - B.card

theorem valuationError_union {B C : Finset ℕ} (hd : Disjoint B C)
    (hB : ∀ n ∈ B, 0 < n) (hC : ∀ n ∈ C, 0 < n) :
    valuationError (B ∪ C) = valuationError B + valuationError C := by
  unfold valuationError product
  rw [prod_union hd, Nat.multiplicity_mul (prod_pos hB).ne' (prod_pos hC).ne',
    Nat.cast_add, card_union_of_disjoint hd, Nat.cast_add]
  ring

theorem valuationError_biUnion {ι : Type*} (S : Finset ι) (F : ι → Finset ℕ)
    (hd : (↑S : Set ι).PairwiseDisjoint F) (hpos : ∀ i ∈ S, ∀ n ∈ F i, 0 < n) :
    valuationError (S.biUnion F) = ∑ i ∈ S, valuationError (F i) := by
  classical
  unfold valuationError product
  rw [prod_biUnion hd, valuation_two_prod S (fun i => ∏ n ∈ F i, n)
    (fun i hi => prod_pos (hpos i hi)), card_biUnion hd, Nat.cast_sum, sum_sub_distrib]

/-- The error in Legendre's formula on a single integer interval is at most one
binary digit-length bound, using the difference of two digit sums. -/
theorem valuationError_interval {a b N : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    |valuationError (Icc a b)| ≤ ((Nat.log 2 N + 1 : ℕ) : ℤ) := by
  have hval := interval_valuation_two (b := b + 1) ha (by omega : a ≤ b + 1)
  have hprod : segment id a (b + 1) = product (Icc a b) := by
    simp only [segment, Nat.Ico_succ_right, product, id_eq]
  rw [hprod] at hval
  have hlen : b + 1 - a = (Icc a b).card := by simp only [Nat.card_Icc]
  rw [hlen] at hval
  simp only [Nat.add_sub_cancel] at hval
  have hx : (binaryDigitSum b : ℤ) ≤ (Nat.log 2 N + 1 : ℕ) :=
    by exact_mod_cast binaryDigitSum_le_log_of_le hb
  have hy : (binaryDigitSum (a - 1) : ℤ) ≤ (Nat.log 2 N + 1 : ℕ) :=
    by exact_mod_cast binaryDigitSum_le_log_of_le (show a - 1 ≤ N by omega)
  have hx0 : (0 : ℤ) ≤ binaryDigitSum b := Int.natCast_nonneg _
  have hy0 : (0 : ℤ) ≤ binaryDigitSum (a - 1) := Int.natCast_nonneg _
  unfold valuationError
  apply abs_le.mpr
  constructor <;> linarith

/-- Full-span factorization by the permanent holes of a final block. -/
theorem final_block_hole_union (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) :
    ∃ S : Finset PrimeRegion,
      (∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) ∧
      (∀ R ∈ S, R.left ∈ B ∧ R.right ∈ B) ∧
      (↑S : Set PrimeRegion).PairwiseDisjoint (fun R => Ioo R.left R.right) ∧
      Disjoint B (S.biUnion (fun R => Ioo R.left R.right)) ∧
      B ∪ S.biUnion (fun R => Ioo R.left R.right) = Icc (B.min' hB.1) (B.max' hB.1) := by
  classical
  obtain ⟨S, hS, hends, hdesc⟩ := final_block_region_description P hP hB
  refine ⟨S, hS, hends, ?_, ?_, ?_⟩
  · intro R hR Q hQ hne
    exact permanent_regions_disjoint P ((hS R).mp hR).1 ((hS Q).mp hQ).1 hne
  · apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨R, hR, hin⟩ := mem_biUnion.mp hn'
    exact ((hdesc n).mp hn).2.2 R hR (mem_Ioo.mp hin)
  · ext n
    rw [mem_union, mem_biUnion, mem_Icc]
    constructor
    · rintro (hn | ⟨R, hR, hnR⟩)
      · exact ⟨B.min'_le _ hn, B.le_max' _ hn⟩
      · have hl := B.min'_le _ (hends R hR).1
        have hr := B.le_max' _ (hends R hR).2
        have := mem_Ioo.mp hnR
        constructor <;> omega
    · intro hn
      by_cases hBmem : n ∈ B
      · exact Or.inl hBmem
      · right
        have hn' : ¬ ∀ R ∈ S, ¬ R.Contains n := fun h => hBmem ((hdesc n).mpr ⟨hn.1, hn.2, h⟩)
        push_neg at hn'
        simpa only [mem_Ioo, PrimeRegion.Contains] using hn'

/-- Binary surplus control for an actual final block, without postulating a run
partition. Its full span is partitioned into the block and permanent holes. -/
theorem final_block_valuation_bound (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {N : ℕ}
    (hN : ∀ n ∈ B, n ≤ N) :
    ∃ S : Finset PrimeRegion,
      (∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) ∧
      |valuationError B| ≤ ((S.card + 1 : ℕ) : ℤ) * ((Nat.log 2 N + 1 : ℕ) : ℤ) := by
  classical
  obtain ⟨S, hS, hends, hdis, hBdis, hunion⟩ := final_block_hole_union P hP hB
  let M : ℤ := (Nat.log 2 N + 1 : ℕ)
  have hpos : ∀ n ∈ B, 0 < n := by
    intro n hn
    have := (hB.2.1 n hn 0).1
    have := hP.start_three
    omega
  have hholepos : ∀ R ∈ S, ∀ n ∈ Ioo R.left R.right, 0 < n := by
    intro R _ n hn
    have := (mem_Ioo.mp hn).1
    omega
  have hholespos : ∀ n ∈ S.biUnion (fun R => Ioo R.left R.right), 0 < n := by
    intro n hn
    obtain ⟨R, hR, hn⟩ := mem_biUnion.mp hn
    exact hholepos R hR n hn
  have hbound : ∀ R ∈ S, |valuationError (Ioo R.left R.right)| ≤ M := by
    intro R hR
    have heq : Ioo R.left R.right = Icc (R.left + 1) (R.right - 1) := by
      ext n
      simp only [mem_Ioo, mem_Icc]
      have := R.ordered
      omega
    rw [heq]
    have hgap := primes_not_consecutive R.left_prime R.right_prime
      (hP.start_three.trans (hB.2.1 R.left (hends R hR).1 0).1) R.ordered
    exact valuationError_interval (by omega) (by omega)
      (Nat.sub_le _ _ |>.trans (hN R.right (hends R hR).2))
  have hsum : |∑ R ∈ S, valuationError (Ioo R.left R.right)| ≤ (S.card : ℤ) * M := by
    calc
      _ ≤ ∑ R ∈ S, |valuationError (Ioo R.left R.right)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _R ∈ S, M := sum_le_sum hbound
      _ = _ := by simp
  have hval := valuationError_union hBdis hpos hholespos
  rw [hunion, valuationError_biUnion S _ hdis hholepos] at hval
  have hab := B.min'_le _ (B.max'_mem hB.1)
  have hspan := valuationError_interval (show 1 ≤ B.min' hB.1 from hpos _ (B.min'_mem hB.1))
    hab (hN _ (B.max'_mem hB.1))
  refine ⟨S, hS, ?_⟩
  have herr : valuationError B = valuationError (Icc (B.min' hB.1) (B.max' hB.1)) -
      ∑ R ∈ S, valuationError (Ioo R.left R.right) := by linarith
  rw [herr]
  calc
    _ ≤ |valuationError (Icc (B.min' hB.1) (B.max' hB.1))| +
        |∑ R ∈ S, valuationError (Ioo R.left R.right)| := abs_sub _ _
    _ ≤ M + (S.card : ℤ) * M := add_le_add hspan hsum
    _ = _ := by dsimp [M]; push_cast; ring

/-- The binary surplus inequality for a final collision. The hole count is the
number of permanent regions actually crossed by its lower block. -/
theorem final_collision_binary_surplus (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d : ℕ}
    (hc : 1 ≤ c) (hcd : c ≤ d) (hN : ∀ n ∈ B, n ≤ d)
    (heq : product B = product (Icc c d)) :
    ∃ S : Finset PrimeRegion,
      (∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) ∧
      |(B.card : ℤ) - (d + 1 - c : ℕ)| ≤
        ((S.card + 2 : ℕ) : ℤ) * ((Nat.log 2 d + 1 : ℕ) : ℤ) := by
  obtain ⟨S, hS, hbound⟩ := final_block_valuation_bound P hP hB hN
  have hupper := valuationError_interval hc hcd (le_refl d)
  have herr : (B.card : ℤ) - (d + 1 - c : ℕ) =
      valuationError (Icc c d) - valuationError B := by
    simp only [valuationError, heq, Nat.card_Icc]
    ring
  refine ⟨S, hS, ?_⟩
  rw [herr]
  calc
    _ ≤ |valuationError (Icc c d)| + |valuationError B| := abs_sub _ _
    _ ≤ ((Nat.log 2 d + 1 : ℕ) : ℤ) +
        ((S.card + 1 : ℕ) : ℤ) * ((Nat.log 2 d + 1 : ℕ) : ℤ) := add_le_add hupper hbound
    _ = _ := by push_cast; ring

end Erdos421
