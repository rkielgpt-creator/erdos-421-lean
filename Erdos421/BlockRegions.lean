module

public import Erdos421.PermanentRegions


@[expose] public section

namespace Erdos421
open Finset

/-- An integer of the region lies between two members of the block. -/
def Crosses (B : Finset ℕ) (R : PrimeRegion) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ n, a ≤ n ∧ n ≤ b ∧ R.Contains n

theorem final_block_region_description (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) :
    ∃ S : Finset PrimeRegion,
      (∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) ∧
      (∀ R ∈ S, R.left ∈ B ∧ R.right ∈ B) ∧
      ∀ n, n ∈ B ↔ B.min' hB.1 ≤ n ∧ n ≤ B.max' hB.1 ∧ ∀ R ∈ S, ¬ R.Contains n := by
  classical
  let a := B.min' hB.1
  let b := B.max' hB.1
  have ha : a ∈ B := B.min'_mem hB.1
  have hb : b ∈ B := B.max'_mem hB.1
  obtain ⟨u, hu⟩ := hP.cutoff_unbounded b
  have hcurrent : IsBlock (sweepKept P u) B := final_block_current P hP hB
    (fun n hn => (Nat.cast_le.mpr (B.le_max' n hn)).trans_lt hu)
  let S := (sweepStates P u).toFinset.filter (Crosses B)
  have hends : ∀ R ∈ S, R.left ∈ B ∧ R.right ∈ B := by
    intro R hR
    obtain ⟨hstate, x, hx, y, hy, n, hxn, hny, hn⟩ := mem_filter.mp hR
    exact region_endpoints_in_block (sweepStates_endpoints_kept P u)
      hcurrent hx hy hxn hny (List.mem_toFinset.mp hstate) hn
  have hperm : ∀ R ∈ S, PermanentRegion P R := by
    intro R hR
    apply low_region_permanent P hP (List.mem_toFinset.mp (mem_filter.mp hR).1)
    exact (Nat.cast_le.mpr (B.le_max' _ (hends R hR).2)).trans_lt hu
  have hdesc : ∀ n, n ∈ B ↔ a ≤ n ∧ n ≤ b ∧ ∀ R ∈ S, ¬ R.Contains n := by
    intro n
    constructor
    · intro hn
      refine ⟨B.min'_le _ hn, B.le_max' _ hn, ?_⟩
      intro R hR hin
      exact permanent_region_deleted P (hperm R hR) hin (hB.2.1 n hn)
    · rintro ⟨han, hnb, hnot⟩
      apply hcurrent.2.2 a ha b hb n _ han hnb
      refine ⟨(hcurrent.2.1 a ha).1.trans han, ?_⟩
      intro R hR hnR
      exact hnot R (mem_filter.mpr ⟨List.mem_toFinset.mpr hR,
        a, ha, b, hb, n, han, hnb, hnR⟩) hnR
  refine ⟨S, ?_, hends, hdesc⟩
  intro R
  constructor
  · intro hR
    exact ⟨hperm R hR, (mem_filter.mp hR).2⟩
  · rintro ⟨hR, x, hx, y, hy, n, hxn, hny, hnR⟩
    have han := (B.min'_le x hx).trans hxn
    have hnb := hny.trans (B.le_max' y hy)
    have hnB : n ∉ B := fun hn => permanent_region_deleted P hR hnR (hB.2.1 n hn)
    have hex : ∃ Q ∈ S, Q.Contains n := by
      by_contra h
      push_neg at h
      exact hnB ((hdesc n).mpr ⟨han, hnb, h⟩)
    obtain ⟨Q, hQ, hnQ⟩ := hex
    exact (permanent_regions_eq_of_common_point P hR (hperm Q hQ) hnR hnQ) ▸ hQ

/-- A block that crosses no permanent region is an ordinary integer interval. -/
theorem final_block_no_regions_interval (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B)
    (hno : ∀ R, PermanentRegion P R → ¬ Crosses B R) :
    B = Icc (B.min' hB.1) (B.max' hB.1) := by
  obtain ⟨S, hS, _, hdesc⟩ := final_block_region_description P hP hB
  ext n
  rw [hdesc, mem_Icc]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro hn
    refine ⟨hn.1, hn.2, ?_⟩
    intro R hR
    exact False.elim (hno R ((hS R).mp hR).1 ((hS R).mp hR).2)

/-- With one crossed region, the two ordinary runs are pinned to its endpoints. -/
theorem final_block_one_region_runs (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {R : PrimeRegion}
    (hR : PermanentRegion P R) (hcross : Crosses B R)
    (honly : ∀ Q, PermanentRegion P Q → Crosses B Q → Q = R) :
    R.left ∈ B ∧ R.right ∈ B ∧
      B = Icc (B.min' hB.1) R.left ∪ Icc R.right (B.max' hB.1) := by
  obtain ⟨S, hS, hends, hdesc⟩ := final_block_region_description P hP hB
  have hmem : R ∈ S := (hS R).mpr ⟨hR, hcross⟩
  have hend := hends R hmem
  refine ⟨hend.1, hend.2, ?_⟩
  have hl := B.min'_le R.left hend.1
  have hr := B.le_max' R.right hend.2
  have horder := R.ordered
  ext n
  rw [hdesc, mem_union, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨ha, hb, hnot⟩
    have := hnot R hmem
    unfold PrimeRegion.Contains at this
    omega
  · intro hn
    refine ⟨by omega, by omega, ?_⟩
    intro Q hQ hQn
    have heq := honly Q ((hS Q).mp hQ).1 ((hS Q).mp hQ).2
    subst Q
    unfold PrimeRegion.Contains at hQn
    omega

/-- Exact natural-number run lengths in the pinning formula. -/
theorem final_block_one_region_pinned (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {R : PrimeRegion}
    (hR : PermanentRegion P R) (hcross : Crosses B R)
    (honly : ∀ Q, PermanentRegion P Q → Crosses B Q → Q = R) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ 0 < k₂ ∧ k₁ ≤ R.left ∧
      B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1) ∧
      B.card = k₁ + k₂ := by
  classical
  obtain ⟨hlB, hrB, hrepr⟩ := final_block_one_region_runs P hP hB hR hcross honly
  let a := B.min' hB.1
  let b := B.max' hB.1
  have ha : a ≤ R.left := B.min'_le _ hlB
  have hb : R.right ≤ b := B.le_max' _ hrB
  have hap : 1 ≤ a := by
    have hstart := (hB.2.1 a (B.min'_mem hB.1) 0).1
    have := hP.start_three
    omega
  refine ⟨R.left - a + 1, b - R.right + 1, by omega, by omega, by omega, ?_, ?_⟩
  · have hleft : R.left - (R.left - a + 1) + 1 = a := by omega
    have hright : R.right + (b - R.right + 1) - 1 = b := by omega
    simpa only [hleft, hright] using hrepr
  · have hd : Disjoint (Icc a R.left) (Icc R.right b) := by
      apply disjoint_left.mpr
      intro n hn hn'
      have := mem_Icc.mp hn
      have := mem_Icc.mp hn'
      have := R.ordered
      omega
    rw [hrepr, card_union_of_disjoint hd]
    simp only [Nat.card_Icc]
    omega

end Erdos421
