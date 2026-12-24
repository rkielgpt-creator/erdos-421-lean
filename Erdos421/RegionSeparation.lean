module

public import Erdos421.BlockRegions


@[expose] public section

namespace Erdos421
open Finset

theorem closed_pair_orientation {Λ : ℕ → ℝ} {S : List PrimeRegion}
    (hS : Closed Λ S) {R Q : PrimeRegion} (hR : R ∈ S) (hQ : Q ∈ S) (hne : R ≠ Q) :
    Separated Λ R Q ∨ Separated Λ Q R := by
  induction S with
  | nil => simp at hR
  | cons A tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hS
    rcases List.mem_cons.mp hR with hR | hR
    · subst R
      rcases List.mem_cons.mp hQ with hQ | hQ
      · exact False.elim (hne hQ.symm)
      · exact Or.inr (hhead Q hQ)
    · rcases List.mem_cons.mp hQ with hQ | hQ
      · subst Q
        exact Or.inl (hhead R hR)
      · exact ih htail hR hQ

theorem permanent_pair_orientation (P : SweepParameters) {R Q : PrimeRegion}
    (hR : PermanentRegion P R) (hQ : PermanentRegion P Q) (hne : R ≠ Q) :
    Separated P.connectorScale R Q ∨ Separated P.connectorScale Q R := by
  obtain ⟨u, huR, huQ⟩ := permanent_regions_common_state P hR hQ
  exact closed_pair_orientation (sweepStates_invariants P u).1 huR huQ hne

theorem permanent_left_injective (P : SweepParameters) {R Q : PrimeRegion}
    (hR : PermanentRegion P R) (hQ : PermanentRegion P Q) (heq : R.left = Q.left) : R = Q := by
  by_contra hne
  rcases permanent_pair_orientation P hR hQ hne with h | h
  all_goals
    have := h.1
    have := R.ordered
    have := Q.ordered
    omega

theorem permanent_separated_of_left_lt (P : SweepParameters) {R Q : PrimeRegion}
    (hR : PermanentRegion P R) (hQ : PermanentRegion P Q) (hlt : R.left < Q.left) :
    Separated P.connectorScale R Q := by
  have hne : R ≠ Q := fun h => by subst R; omega
  rcases permanent_pair_orientation P hR hQ hne with h | h
  · exact h
  · have := h.1
    have := Q.ordered
    omega

/-- Each crossed region except the leftmost has a preceding kept interval of
length `L`. These intervals are disjoint, so their total fits in the block. -/
theorem final_block_region_separation_budget (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) (S : Finset PrimeRegion)
    (hS : ∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R)
    {L : ℕ} (hL : (L : ℝ) ≤ P.connectorScale (B.min' hB.1)) :
    (S.card - 1) * L ≤ B.card := by
  classical
  obtain ⟨S', hS', hends', hdesc'⟩ := final_block_region_description P hP hB
  have heq : S' = S := by ext R; rw [hS', hS]
  subst S'
  have hperm : ∀ R ∈ S, PermanentRegion P R := fun R hR => ((hS R).mp hR).1
  by_cases hnonempty : S.Nonempty
  · let lefts := S.image PrimeRegion.left
    have hlefts : lefts.Nonempty := hnonempty.image PrimeRegion.left
    obtain ⟨R₀, hR₀, hmin⟩ := mem_image.mp (lefts.min'_mem hlefts)
    have hminR : ∀ R ∈ S, R₀.left ≤ R.left := by
      intro R hR
      rw [hmin]
      exact lefts.min'_le _ (mem_image.mpr ⟨R, hR, rfl⟩)
    let T := S.erase R₀
    let I := fun R : PrimeRegion => Icc (R.left + 1 - L) R.left
    have hbase : ∀ R ∈ T, B.min' hB.1 ≤ R.left + 1 - L ∧ L ≤ R.left + 1 := by
      intro R hR
      obtain ⟨hRne, hRS⟩ := mem_erase.mp hR
      have hlt : R₀.left < R.left := by
        have hle := hminR R hRS
        have hneq : R₀.left ≠ R.left := fun h => hRne
          (permanent_left_injective P (hperm R hRS) (hperm R₀ hR₀) h.symm)
        omega
      have hsep := permanent_separated_of_left_lt P (hperm R₀ hR₀) (hperm R hRS) hlt
      have hscale := hP.connector_mono
        (show B.min' hB.1 ≤ R₀.left + 1 from (B.min'_le _ (hends' R₀ hR₀).1).trans (Nat.le_succ _))
      have hn : L + R₀.right < R.left + 1 := by
        have : (L : ℝ) + R₀.right < (R.left : ℝ) + 1 := by linarith [hsep.2]
        exact_mod_cast this
      have ha := B.min'_le _ (hends' R₀ hR₀).1
      have := R₀.ordered
      constructor <;> omega
    have hkept : ∀ R ∈ T, I R ⊆ B := by
      intro R hR n hn
      have hRS := (mem_erase.mp hR).2
      obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
      apply (hdesc' n).mpr
      refine ⟨(hbase R hR).1.trans hnlo, hnhi.trans (B.le_max' _ (hends' R hRS).1), ?_⟩
      intro Q hQ hnQ
      by_cases hQR : Q.left < R.left
      · have hsep := permanent_separated_of_left_lt P (hperm Q hQ) (hperm R hRS) hQR
        have hscale := hP.connector_mono
          (show B.min' hB.1 ≤ Q.left + 1 from (B.min'_le _ (hends' Q hQ).1).trans (Nat.le_succ _))
        have hQN : L + Q.right < R.left + 1 := by
          have : (L : ℝ) + Q.right < (R.left : ℝ) + 1 := by linarith [hsep.2]
          exact_mod_cast this
        have := hnQ.2
        omega
      · have := hnQ.1
        omega
    have hdis : (↑T : Set PrimeRegion).PairwiseDisjoint I := by
      intro R hR Q hQ hne
      have hRS := (mem_erase.mp hR).2
      have hQS := (mem_erase.mp hQ).2
      have hleftne : R.left ≠ Q.left := fun h => hne (permanent_left_injective P (hperm R hRS) (hperm Q hQS) h)
      apply disjoint_left.mpr
      intro n hnR hnQ
      have hleft : ∀ A ∈ S, ∀ C ∈ S, A.left < C.left → A.left < C.left + 1 - L := by
        intro A hA C hC hAC
        have hsep := permanent_separated_of_left_lt P (hperm A hA) (hperm C hC) hAC
        have hscale := hP.connector_mono
          (show B.min' hB.1 ≤ A.left + 1 from (B.min'_le _ (hends' A hA).1).trans (Nat.le_succ _))
        have hn : L + A.right < C.left + 1 := by
          have : (L : ℝ) + A.right < (C.left : ℝ) + 1 := by linarith [hsep.2]
          exact_mod_cast this
        have := A.ordered
        omega
      obtain ⟨hnRlo, hnRhi⟩ := mem_Icc.mp hnR
      obtain ⟨hnQlo, hnQhi⟩ := mem_Icc.mp hnQ
      rcases lt_or_gt_of_ne hleftne with h | h
      · have := hleft R hRS Q hQS h
        omega
      · have := hleft Q hQS R hRS h
        omega
    have hcard : ∀ R ∈ T, (I R).card = L := by
      intro R hR
      have := (hbase R hR).2
      simp only [I, Nat.card_Icc]
      omega
    have hbudget : (T.biUnion I).card ≤ B.card := card_le_card (by
      intro n hn
      obtain ⟨R, hR, hn⟩ := mem_biUnion.mp hn
      exact hkept R hR hn)
    rw [card_biUnion hdis] at hbudget
    simp only [sum_congr rfl hcard, sum_const, smul_eq_mul] at hbudget
    simpa only [T, card_erase_of_mem hR₀] using hbudget
  · simp [not_nonempty_iff_eq_empty.mp hnonempty]

end Erdos421
