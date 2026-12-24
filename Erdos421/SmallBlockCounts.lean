module

public import Erdos421.PinnedCounts


@[expose] public section

namespace Erdos421
open Finset
open scoped Classical

theorem block_eq_filtered_span {A : Set ℕ} {B : Finset ℕ} (hB : IsBlock A B) :
    B = (Icc (B.min' hB.1) (B.max' hB.1)).filter (fun n => n ∈ A) := by
  classical
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · intro hn
    exact ⟨⟨B.min'_le _ hn, B.le_max' _ hn⟩, hB.2.1 n hn⟩
  · rintro ⟨⟨hlo, hhi⟩, hn⟩
    exact hB.2.2 _ (B.min'_mem hB.1) _ (B.max'_mem hB.1) n hn hlo hhi

noncomputable def boundedBlocks (A : Set ℕ) (X : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 X).product (Icc 1 X)).image (fun ab => (Icc ab.1 ab.2).filter (fun n => n ∈ A))

theorem boundedBlocks_card (A : Set ℕ) (X : ℕ) : (boundedBlocks A X).card ≤ X ^ 2 := by
  have hc : ((Icc 1 X).product (Icc 1 X)).card = X ^ 2 := by
    simp only [finset_product_card, Nat.card_Icc, Nat.add_sub_cancel, pow_two]
  exact card_image_le.trans hc.le

theorem block_mem_boundedBlocks {A : Set ℕ} {B : Finset ℕ} (hB : IsBlock A B) {X : ℕ}
    (hpos : ∀ n ∈ B, 1 ≤ n) (hX : ∀ n ∈ B, n ≤ X) : B ∈ boundedBlocks A X := by
  apply mem_image.mpr
  refine ⟨(B.min' hB.1, B.max' hB.1), ?_, (block_eq_filtered_span hB).symm⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hpos _ (B.min'_mem hB.1), hX _ (B.min'_mem hB.1)⟩,
    mem_Icc.mpr ⟨hpos _ (B.max'_mem hB.1), hX _ (B.max'_mem hB.1)⟩⟩

noncomputable def smallBlockIntervalCandidates (A : Set ℕ) (X N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N).product (Icc 1 (X * (Nat.log 2 N + 1)))).filter
    (fun cm => ∃ B ∈ boundedBlocks A X, product (Icc cm.1 (cm.1 + cm.2 - 1)) = product B)

/-- The small-lower-block count, with the cubic dependence on the cutoff made
explicit. At `X = floor(N^(1/5))` this is the paper's `N^(3/5) log N` bound. -/
theorem smallBlockIntervalCandidates_card (A : Set ℕ) (X N : ℕ) :
    (smallBlockIntervalCandidates A X N).card ≤ X ^ 3 * (Nat.log 2 N + 1) := by
  have h := upper_interval_solutions_count (boundedBlocks A X) product N (X * (Nat.log 2 N + 1))
  have hb : (smallBlockIntervalCandidates A X N).card ≤
      (boundedBlocks A X).card * (X * (Nat.log 2 N + 1)) := by
    exact h
  have hc := Nat.mul_le_mul_right (X * (Nat.log 2 N + 1)) (boundedBlocks_card A X)
  have heq : X ^ 2 * (X * (Nat.log 2 N + 1)) = X ^ 3 * (Nat.log 2 N + 1) := by ring
  exact hb.trans (hc.trans_eq heq)

/-- Every small lower block of one fixed kept set contributes to this finite
candidate family. The upper interval need not itself survive. -/
theorem small_block_certificate_mem {A : Set ℕ} {B : Finset ℕ} (hB : IsBlock A B)
    {c d X N : ℕ} (hc : 2 ≤ c) (hcd : c ≤ d) (hdN : d ≤ N)
    (hpos : ∀ n ∈ B, 1 ≤ n) (hX : ∀ n ∈ B, n ≤ X) (hBN : ∀ n ∈ B, n ≤ N)
    (heq : product B = product (Icc c d)) :
    (c, d + 1 - c) ∈ smallBlockIntervalCandidates A X N := by
  have hmem := block_mem_boundedBlocks hB hpos hX
  have hcard : B.card ≤ X := by
    have hsub : B ⊆ Icc 1 X := fun n hn => mem_Icc.mpr ⟨hpos n hn, hX n hn⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have hm := collision_lower_card_log_bound
    (B := Icc c d) (C := B) (d := N)
    (fun n hn => hc.trans (mem_Icc.mp hn).1) hBN heq.symm
  simp only [Nat.card_Icc] at hm
  have hmlen : d + 1 - c ≤ X * (Nat.log 2 N + 1) :=
    hm.trans (Nat.mul_le_mul_right _ hcard)
  have hu : c + (d + 1 - c) - 1 = d := by omega
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hcd.trans hdN⟩,
    mem_Icc.mpr ⟨by omega, hmlen⟩⟩, B, hmem, ?_⟩
  simpa only [hu] using heq.symm

/-- Type I ordinary intervals can use the same count with the universal kept
set; they need not be blocks of the actual final set. -/
theorem ordinaryInterval_is_block_univ {B : Finset ℕ} (hB : OrdinaryInterval B) :
    IsBlock Set.univ B := by
  obtain ⟨a, b, hab, rfl⟩ := hB
  refine ⟨nonempty_Icc.mpr hab, fun _ _ => Set.mem_univ _, ?_⟩
  intro x hx y hy n _ hxn hny
  exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans hxn, hny.trans (mem_Icc.mp hy).2⟩

end Erdos421
