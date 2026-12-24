module

public import Erdos421.SelectionCounts


@[expose] public section

namespace Erdos421
open Finset
open scoped Classical

/-- Every new deletion below N occurs no later than stage 2N. -/
theorem newly_deleted_stage_bound (P : SweepParameters) (hP : LocalScales P)
    {u n N : ℕ} (hnN : n ≤ N) (hkept : n ∈ sweepKept P u)
    (hdel : n ∉ sweepKept P (u + 1)) :
    P.start + u ≤ 2 * N ∧ ∃ G, Eligible P (sweepStates P u) (P.start + u) G := by
  have hlocal := sweep_new_deletion_lower P hP hkept hdel
  have hw := hP.window_small (P.start + u) (by omega)
  have hnN' : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have htime : P.start + u ≤ 2 * N := by
    have ht : (0 : ℝ) ≤ (P.start + u : ℕ) := Nat.cast_nonneg _
    have hb : ((P.start + u : ℕ) : ℝ) ≤ 2 * N := by nlinarith
    exact_mod_cast hb
  refine ⟨htime, ?_⟩
  by_contra h
  apply hdel
  simpa only [sweepKept, sweepStates, sweepStep, dif_neg h] using hkept

/-- New connector deletions, excluding the primary gap interior. -/
noncomputable def newConnectorPoints (P : SweepParameters) (u N : ℕ) : Finset ℕ :=
  (Icc P.start N).filter (fun n => n ∈ sweepKept P u ∧ n ∉ sweepKept P (u + 1) ∧
    ∀ G, Eligible P (sweepStates P u) (P.start + u) G → ¬ G.Contains n)

theorem newConnectorPoints_card (P : SweepParameters) (hP : LocalScales P) (u N : ℕ) :
    (newConnectorPoints P u N).card ≤ ⌈P.connectorScale (2 * N)⌉₊ := by
  classical
  by_cases hnon : (newConnectorPoints P u N).Nonempty
  · obtain ⟨n, hn⟩ := hnon
    obtain ⟨hnI, hkept, hdel, hnot⟩ := mem_filter.mp hn
    obtain ⟨htime, hsel⟩ := newly_deleted_stage_bound P hP (mem_Icc.mp hnI).2 hkept hdel
    let G := hsel.choose
    have hG : Eligible P (sweepStates P u) (P.start + u) G := hsel.choose_spec
    have hbefore := old_regions_before_new_gap (sweepStates_invariants P u).2.2
      (hG.2.2.1 _ hG.2.1) hG.2.1
    have hconn : ∀ m ∈ newConnectorPoints P u N, ∃ R tail,
        sweepStates P u = R :: tail ∧
        (G.left : ℝ) + 1 - R.right ≤ P.connectorScale (R.left + 1) ∧ R.right ≤ m ∧ m ≤ G.left := by
      intro m hm
      obtain ⟨_, hmkept, hmdel, hmnot⟩ := mem_filter.mp hm
      have hdel' : m ∉ listKept P.start (insertRight P.connectorScale G.toPrimeRegion (sweepStates P u)) := by
        simpa only [sweepKept, sweepStates, sweepStep, dif_pos hsel] using hmdel
      rcases insertRight_new_deletion hbefore hmkept hdel' with hin | hc
      · exact False.elim (hmnot G hG hin)
      · exact hc
    obtain ⟨R, tail, hstate, hmerge, _, _⟩ := hconn n hn
    have hsub : newConnectorPoints P u N ⊆ Icc R.right G.left := by
      intro m hm
      obtain ⟨Q, tail', hstate', _, hlo, hhi⟩ := hconn m hm
      have hQR : Q = R := (List.cons.inj (hstate'.symm.trans hstate)).1
      subst Q
      exact mem_Icc.mpr ⟨hlo, hhi⟩
    have hRG := hbefore R (by simp [hstate])
    have hRt : R.left + 1 ≤ P.start + u := by have := R.ordered; have := hG.2.1.1; omega
    have hscale := hP.connector_mono (hRt.trans htime)
    have hcard : ((Icc R.right G.left).card : ℝ) ≤ P.connectorScale (2 * N) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : R.right ≤ G.left + 1), Nat.cast_add, Nat.cast_one]
      linarith
    exact (card_le_card hsub).trans (Nat.cast_le.mp (hcard.trans (Nat.le_ceil _)))
  · simp only [not_nonempty_iff_eq_empty.mp hnon, card_empty, Nat.zero_le]

noncomputable def shortGapPoints (P : SweepParameters) (u N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => ∃ G, Eligible P (sweepStates P u) (P.start + u) G ∧
    G.width < P.gapScale G.left ∧ G.Contains n)

theorem shortGapPoints_card (P : SweepParameters) (hP : LocalScales P) (u N M : ℕ)
    (htime : P.start + u ≤ M) : (shortGapPoints P u N).card ≤ ⌈P.gapScale M⌉₊ := by
  classical
  by_cases hnon : (shortGapPoints P u N).Nonempty
  · obtain ⟨n, hn⟩ := hnon
    obtain ⟨_, G, hG, hshort, _⟩ := mem_filter.mp hn
    have hinside : ∀ m ∈ shortGapPoints P u N, G.Contains m := by
      intro m hm
      obtain ⟨_, H, hH, _, hin⟩ := mem_filter.mp hm
      exact eligible_unique hG hH ▸ hin
    have hc := block_card_lt_gap_width hinside
    have hscale := hP.gap_mono (hG.2.1.1.le.trans htime)
    exact Nat.cast_le.mp (hc.le.trans (hshort.le.trans (hscale.trans (Nat.le_ceil _))))
  · simp only [not_nonempty_iff_eq_empty.mp hnon, card_empty, Nat.zero_le]

noncomputable def finalDeletedShell (P : SweepParameters) (N : ℕ) : Finset ℕ :=
  (Ioc (N / 2) N).filter (fun n => n ∉ sweepFinal P)

/-- Every final deletion in a shell is charged to the finite initial prefix, a
long-gap interior, a selected short-gap interior, or a connector. -/
theorem finalDeletedShell_cover (n₀ N : ℕ) (hP : LocalScales (manuscriptParameters n₀)) :
    finalDeletedShell (manuscriptParameters n₀) N ⊆
      range n₀ ∪ longInteriorShell manuscriptTheta N ∪
      (shortPrimaryEventsThrough (manuscriptParameters n₀) (2 * N)).biUnion
        (fun u => shortGapPoints (manuscriptParameters n₀) u N) ∪
      (primaryEventsThrough (manuscriptParameters n₀) (2 * N)).biUnion
        (fun u => newConnectorPoints (manuscriptParameters n₀) u N) := by
  classical
  let P := manuscriptParameters n₀
  intro n hn
  obtain ⟨hnI, hfinal⟩ := mem_filter.mp hn
  obtain ⟨hnlo, hnN⟩ := mem_Ioc.mp hnI
  by_cases hstart : n₀ ≤ n
  · obtain ⟨u, hkept, hdel⟩ := finally_deleted_has_first_step P hstart hfinal
    obtain ⟨htime, G, hG⟩ := newly_deleted_stage_bound P hP hnN hkept hdel
    by_cases hin : G.Contains n
    · by_cases hlong : P.gapScale G.left ≤ G.width
      · have hm : n ∈ longInteriorShell manuscriptTheta N :=
          mem_filter.mpr ⟨hnI, G, hin, hlong⟩
        simp only [mem_union]
        tauto
      · have hshort : G.width < P.gapScale G.left := lt_of_not_ge hlong
        have hu : u ∈ shortPrimaryEventsThrough P (2 * N) :=
          mem_filter.mpr ⟨mem_range.mpr (by omega), htime, G, hG, hshort⟩
        have hp : n ∈ shortGapPoints P u N :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnN⟩, G, hG, hshort, hin⟩
        have hm : n ∈ (shortPrimaryEventsThrough P (2 * N)).biUnion (fun u => shortGapPoints P u N) :=
          mem_biUnion.mpr ⟨u, hu, hp⟩
        simp only [mem_union]
        tauto
    · have hloc : associatedLocation P u G ≤ 2 * N := by
        rcases associatedLocation_at_stage P hP.start_three hG with he | he <;> omega
      have hu : u ∈ primaryEventsThrough P (2 * N) :=
        (mem_primaryEventsThrough P hP.start_three (2 * N) u).mpr ⟨G, hG, hloc⟩
      have hp : n ∈ newConnectorPoints P u N := by
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨hstart, hnN⟩, hkept, hdel, ?_⟩
        intro H hH hHin
        exact hin (eligible_unique hG hH ▸ hHin)
      have hm : n ∈ (primaryEventsThrough P (2 * N)).biUnion (fun u => newConnectorPoints P u N) :=
        mem_biUnion.mpr ⟨u, hu, hp⟩
      simp only [mem_union]
      tauto
  · have hm : n ∈ range n₀ := mem_range.mpr (by omega)
    simp only [mem_union]
    tauto

set_option maxHeartbeats 1500000 in
theorem finalDeletedShell_card (n₀ N : ℕ) (hP : LocalScales (manuscriptParameters n₀)) :
    (finalDeletedShell (manuscriptParameters n₀) N).card ≤ n₀ +
      (longInteriorShell manuscriptTheta N).card +
      (shortPrimaryEventsThrough (manuscriptParameters n₀) (2 * N)).card * ⌈ellReal (2 * N)⌉₊ +
      primaryCount (manuscriptParameters n₀) (2 * N) * ⌈lambdaReal (2 * N)⌉₊ := by
  classical
  let P := manuscriptParameters n₀
  have hs : ((shortPrimaryEventsThrough P (2 * N)).biUnion (fun u => shortGapPoints P u N)).card ≤
      (shortPrimaryEventsThrough P (2 * N)).card * ⌈ellReal (2 * N)⌉₊ := by
    calc
      _ ≤ ∑ u ∈ shortPrimaryEventsThrough P (2 * N), (shortGapPoints P u N).card := card_biUnion_le
      _ ≤ ∑ _u ∈ shortPrimaryEventsThrough P (2 * N), ⌈ellReal (2 * N)⌉₊ := by
        apply sum_le_sum
        intro u hu
        simpa only [P, manuscriptParameters, Nat.cast_mul, Nat.cast_ofNat] using
          shortGapPoints_card P hP u N (2 * N) (mem_filter.mp hu).2.1
      _ = _ := by simp
  have hc : ((primaryEventsThrough P (2 * N)).biUnion (fun u => newConnectorPoints P u N)).card ≤
      primaryCount P (2 * N) * ⌈lambdaReal (2 * N)⌉₊ := by
    calc
      _ ≤ ∑ u ∈ primaryEventsThrough P (2 * N), (newConnectorPoints P u N).card := card_biUnion_le
      _ ≤ ∑ _u ∈ primaryEventsThrough P (2 * N), ⌈lambdaReal (2 * N)⌉₊ :=
        sum_le_sum (fun u _ => by
          simpa only [P, manuscriptParameters, Nat.cast_mul, Nat.cast_ofNat] using newConnectorPoints_card P hP u N)
      _ = _ := by simp [primaryCount]
  have hcover := card_le_card (finalDeletedShell_cover n₀ N hP)
  have h1 := card_union_le (range n₀) (longInteriorShell manuscriptTheta N)
  have h2 := card_union_le (range n₀ ∪ longInteriorShell manuscriptTheta N)
    ((shortPrimaryEventsThrough P (2 * N)).biUnion (fun u => shortGapPoints P u N))
  have h3 := card_union_le
    (range n₀ ∪ longInteriorShell manuscriptTheta N ∪
      (shortPrimaryEventsThrough P (2 * N)).biUnion (fun u => shortGapPoints P u N))
    ((primaryEventsThrough P (2 * N)).biUnion (fun u => newConnectorPoints P u N))
  simp only [card_range] at h1
  dsimp only [P] at hs hc h2 h3
  omega

end Erdos421
