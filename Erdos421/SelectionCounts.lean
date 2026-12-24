module

public import Erdos421.CertificateCover
public import Erdos421.GapFamilies


@[expose] public section

namespace Erdos421
open Finset Filter
open scoped Classical

noncomputable def shortPrimaryEventsThrough (P : SweepParameters) (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun u => P.start + u ≤ N ∧ ∃ G : PrimeGap,
    Eligible P (sweepStates P u) (P.start + u) G ∧ G.width < P.gapScale G.left)

theorem short_primary_count_of_cover (P : SweepParameters) (N : ℕ) (A : Finset (ℕ × ℕ))
    (hcover : ∀ u : ℕ, ∀ G : PrimeGap,
      Eligible P (sweepStates P u) (P.start + u) G → G.width < P.gapScale G.left →
      P.start + u ≤ N → ∃ c : ℕ, c ≤ P.start + u ∧ (c, P.start + u + 1 - c) ∈ A) :
    (shortPrimaryEventsThrough P N).card ≤ A.card := by
  classical
  have hex : ∀ u ∈ shortPrimaryEventsThrough P N,
      ∃ c : ℕ, c ≤ P.start + u ∧ (c, P.start + u + 1 - c) ∈ A := by
    intro u hu
    obtain ⟨_, hstage, G, hG, hshort⟩ := mem_filter.mp hu
    exact hcover u G hG hshort hstage
  let f : shortPrimaryEventsThrough P N → A := fun u =>
    ⟨((hex u.val u.property).choose, P.start + u.val + 1 - (hex u.val u.property).choose),
      (hex u.val u.property).choose_spec.2⟩
  apply card_le_card_of_injective (f := f)
  intro u v heq
  have hp := congrArg Subtype.val heq
  change ((hex u.val u.property).choose, P.start + u.val + 1 - (hex u.val u.property).choose) =
    ((hex v.val v.property).choose, P.start + v.val + 1 - (hex v.val v.property).choose) at hp
  obtain ⟨hc, hm⟩ := Prod.mk.inj hp
  have hu := (hex u.val u.property).choose_spec.1
  have hv := (hex v.val v.property).choose_spec.1
  apply Subtype.ext
  omega

/-- The actual number of short selections is bounded by the certificate families. -/
theorem eventually_short_primary_count_cover (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ T : ℕ,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      (shortPrimaryEventsThrough (manuscriptParameters n₀) N).card ≤
        (certificateCandidates (manuscriptParameters n₀) N
          ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ ⌊ellReal N⌋₊ ⌊19 * logScale N⌋₊ T).card := by
  filter_upwards [eventually_short_certificate_cover M hM hJ] with N hN
  intro n₀ T hP hseed
  apply short_primary_count_of_cover
  intro u G hG hshort hstage
  have hcert : SweepCertificate (manuscriptParameters n₀)
      (sweepStates (manuscriptParameters n₀) u) (n₀ + u) G :=
    hG.2.2.2.resolve_left (not_le.mpr hshort)
  exact hN n₀ u G _ _ _ T hP hseed hstage hG.2.1 hshort rfl rfl rfl hcert

/-- A shell of primary locations is covered by its long gaps and the short
selections through the shell's upper endpoint. -/
theorem primary_shell_count (n₀ N : ℕ) (h3 : 3 ≤ n₀) :
    primaryCount (manuscriptParameters n₀) N - primaryCount (manuscriptParameters n₀) (N / 2) ≤
      (longGapsLocated manuscriptTheta N).card +
        (shortPrimaryEventsThrough (manuscriptParameters n₀) N).card := by
  classical
  let P := manuscriptParameters n₀
  let S := primaryEventsThrough P N \ primaryEventsThrough P (N / 2)
  let L := (longGapsLocated manuscriptTheta N).image (fun G => G.left + 1 - n₀)
  have hsub : S ⊆ L ∪ shortPrimaryEventsThrough P N := by
    intro u hu
    obtain ⟨huN, huHalf⟩ := mem_sdiff.mp hu
    obtain ⟨G, hG, hloc⟩ := (mem_primaryEventsThrough P h3 N u).mp huN
    by_cases hlong : P.gapScale G.left ≤ G.width
    · have hleftN : G.left ≤ N := by simpa only [associatedLocation, if_pos hlong] using hloc
      have hhalf : N / 2 < G.left := by
        by_contra h
        apply huHalf
        apply (mem_primaryEventsThrough P h3 (N / 2) u).mpr
        exact ⟨G, hG, by simpa only [associatedLocation, if_pos hlong] using (le_of_not_gt h)⟩
      have hmem : G ∈ longGapsLocated manuscriptTheta N :=
        mem_filter.mpr ⟨mem_gapsThrough.mpr hleftN, hhalf, hlong⟩
      have htime := automatic_first_index P h3 hG.1 hG.2.1 hG.2.2.1 hlong
      apply mem_union_left
      apply mem_image.mpr
      have hstart : P.start = n₀ := rfl
      rw [hstart] at htime
      exact ⟨G, hmem, by omega⟩
    · have hstart : P.start = n₀ := rfl
      have hstage : n₀ + u ≤ N := by simpa only [associatedLocation, if_neg hlong, hstart] using hloc
      apply mem_union_right
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega), hstage, G, hG, lt_of_not_ge hlong⟩
  have hc := (card_le_card hsub).trans (card_union_le L (shortPrimaryEventsThrough P N))
  have hL : L.card ≤ (longGapsLocated manuscriptTheta N).card := card_image_le
  have hsd : S.card = primaryCount P N - primaryCount P (N / 2) :=
    card_sdiff_of_subset (primaryEventsThrough_mono P h3 (Nat.div_le_self N 2))
  rw [hsd] at hc
  exact hc.trans (Nat.add_le_add_right hL _)

/-- An explicit finite budget for the elementary families; the two curve
families appear with their actual cardinalities, to be bounded analytically. -/
theorem certificateCandidates_card_budget (P : SweepParameters) (N X L K T : ℕ) (hT : 0 < T) :
    ((certificateCandidates P N X L K T).card : ℝ) ≤
      (X : ℝ) ^ 3 * ((Nat.log 2 N : ℝ) + 1) +
      (Nat.sqrt N : ℝ) * Nat.log 2 N +
      (Nat.sqrt N : ℝ) * (T + 1) * (K : ℝ) ^ 2 +
      ((ordinaryCurveCandidates N L).card : ℝ) +
      ((pinnedCurveCandidates N K T).card : ℝ) + (N : ℝ) * (K : ℝ) ^ 3 / T := by
  classical
  have hc : (certificateCandidates P N X L K T).card ≤
      (smallBlockIntervalCandidates (sweepFinal P) X N).card +
      (ordinaryUnitValues N).card + (smallPinnedUnitCandidates N T K).card +
      (ordinaryCurveCandidates N L).card + (pinnedCurveCandidates N K T).card +
      (pinnedIntervalCandidates (largePermanentRegions P N T) N K).card := by
    unfold certificateCandidates
    calc
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
      _ ≤ _ := by
        have hfirst := card_union_le (smallBlockIntervalCandidates (sweepFinal P) X N)
          ((ordinaryUnitValues N).image (fun d => (d, 1)))
        have hunit := card_image_le (s := ordinaryUnitValues N) (f := fun d => (d, 1))
        have hpin := card_image_le (s := smallPinnedUnitCandidates N T K) (f := fun d => (d, 1))
        omega
  have ha : ((smallBlockIntervalCandidates (sweepFinal P) X N).card : ℝ) ≤
      (X : ℝ) ^ 3 * ((Nat.log 2 N : ℝ) + 1) := by
    exact_mod_cast smallBlockIntervalCandidates_card (sweepFinal P) X N
  have hb : ((ordinaryUnitValues N).card : ℝ) ≤ (Nat.sqrt N : ℝ) * Nat.log 2 N := by
    exact_mod_cast ordinaryUnitValues_card N
  have hcc : ((smallPinnedUnitCandidates N T K).card : ℝ) ≤
      (Nat.sqrt N : ℝ) * (T + 1) * (K : ℝ) ^ 2 := by
    exact_mod_cast smallPinnedUnitCandidates_card N T K
  have hg : ((pinnedIntervalCandidates (largePermanentRegions P N T) N K).card : ℝ) ≤
      (N : ℝ) * (K : ℝ) ^ 3 / T := by
    apply (le_div_iff₀ (by exact_mod_cast hT : (0 : ℝ) < T)).mpr
    exact_mod_cast large_pinned_interval_budget P N T K
  have hc' : ((certificateCandidates P N X L K T).card : ℝ) ≤
      ((smallBlockIntervalCandidates (sweepFinal P) X N).card : ℝ) +
      ((ordinaryUnitValues N).card : ℝ) + ((smallPinnedUnitCandidates N T K).card : ℝ) +
      ((ordinaryCurveCandidates N L).card : ℝ) + ((pinnedCurveCandidates N K T).card : ℝ) +
      ((pinnedIntervalCandidates (largePermanentRegions P N T) N K).card : ℝ) := by exact_mod_cast hc
  linarith

end Erdos421
