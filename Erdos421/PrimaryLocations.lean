module

public import Erdos421.PrimarySelections


@[expose] public section

namespace Erdos421
open Finset
open scoped Classical

noncomputable def associatedLocation (P : SweepParameters) (u : ℕ) (G : PrimeGap) : ℕ :=
  if P.gapScale G.left ≤ G.width then G.left else P.start + u

/-- The manuscript's primary-event count: long gaps are located at their left
prime, and certificate-selected short gaps at their sweep index. -/
noncomputable def primaryEventsThrough (P : SweepParameters) (Y : ℕ) : Finset ℕ :=
  (range (Y + 2)).filter (fun u => ∃ G,
    Eligible P (sweepStates P u) (P.start + u) G ∧ associatedLocation P u G ≤ Y)

noncomputable def primaryCount (P : SweepParameters) (Y : ℕ) : ℕ :=
  (primaryEventsThrough P Y).card

theorem associatedLocation_at_stage (P : SweepParameters) (h3 : 3 ≤ P.start)
    {u : ℕ} {G : PrimeGap} (hG : Eligible P (sweepStates P u) (P.start + u) G) :
    associatedLocation P u G = P.start + u ∨ associatedLocation P u G + 1 = P.start + u := by
  by_cases hlong : P.gapScale G.left ≤ G.width
  · right
    rw [associatedLocation, if_pos hlong]
    exact (automatic_first_index P h3 hG.1 hG.2.1 hG.2.2.1 hlong).symm
  · left
    simp only [associatedLocation, if_neg hlong]

theorem mem_primaryEventsThrough (P : SweepParameters) (h3 : 3 ≤ P.start) (Y u : ℕ) :
    u ∈ primaryEventsThrough P Y ↔ ∃ G,
      Eligible P (sweepStates P u) (P.start + u) G ∧ associatedLocation P u G ≤ Y := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨G, hG, hloc⟩
    have hu : u < Y + 2 := by
      rcases associatedLocation_at_stage P h3 hG with h | h <;> omega
    exact mem_filter.mpr ⟨mem_range.mpr hu, G, hG, hloc⟩

theorem primaryEventsThrough_mono (P : SweepParameters) (h3 : 3 ≤ P.start) :
    Monotone (primaryEventsThrough P) := by
  intro Y Z hYZ u hu
  obtain ⟨G, hG, hloc⟩ := (mem_primaryEventsThrough P h3 Y u).mp hu
  exact (mem_primaryEventsThrough P h3 Z u).mpr ⟨G, hG, hloc.trans hYZ⟩

theorem primaryCount_mono (P : SweepParameters) (h3 : 3 ≤ P.start) : Monotone (primaryCount P) :=
  fun _ _ h => card_le_card (primaryEventsThrough_mono P h3 h)

theorem primaryCount_below_start (P : SweepParameters) (h3 : 3 ≤ P.start) {Y : ℕ}
    (hY : Y < P.start) : primaryCount P Y = 0 := by
  have hempty : primaryEventsThrough P Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨G, hG, hloc⟩ := (mem_primaryEventsThrough P h3 Y u).mp hu
    have hstart : P.start ≤ associatedLocation P u G := by
      by_cases hlong : P.gapScale G.left ≤ G.width
      · simpa only [associatedLocation, if_pos hlong] using hG.1
      · simp only [associatedLocation, if_neg hlong, Nat.le_add_right]
    omega
  simp [primaryCount, hempty]

/-- At most two primary events can have a given integer location. This explicit
buffer bound is independent of all analytic estimates. -/
theorem primaryCount_local_increment (P : SweepParameters) (h3 : 3 ≤ P.start)
    {Y Z : ℕ} (hYZ : Y ≤ Z) : primaryCount P Z - primaryCount P Y ≤ 2 * (Z - Y) := by
  let S := primaryEventsThrough P Z \ primaryEventsThrough P Y
  have hsub : S ⊆ (Ioc Y Z).image (fun t => t - P.start) ∪
      (Ioc Y Z).image (fun t => t + 1 - P.start) := by
    intro u hu
    obtain ⟨huZ, huY⟩ := mem_sdiff.mp hu
    obtain ⟨G, hG, hlocZ⟩ := (mem_primaryEventsThrough P h3 Z u).mp huZ
    have hlocY : Y < associatedLocation P u G := by
      by_contra h
      exact huY ((mem_primaryEventsThrough P h3 Y u).mpr ⟨G, hG, by omega⟩)
    have hmem : associatedLocation P u G ∈ Ioc Y Z := mem_Ioc.mpr ⟨hlocY, hlocZ⟩
    rcases associatedLocation_at_stage P h3 hG with heq | heq
    · apply mem_union_left
      exact mem_image.mpr ⟨_, hmem, by omega⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨_, hmem, by omega⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_image_le (s := Ioc Y Z) (f := fun t => t - P.start)
  have h2 := card_image_le (s := Ioc Y Z) (f := fun t => t + 1 - P.start)
  have hdiff : S.card = primaryCount P Z - primaryCount P Y :=
    card_sdiff_of_subset (primaryEventsThrough_mono P h3 hYZ)
  rw [hdiff] at hc
  simp only [Nat.card_Ioc] at h1 h2
  omega

/-- A deleted prime at most `Y` is charged to a primary location within the
short analytic buffer to the right of `Y`, even if the sweep stage is later. -/
theorem deleted_prime_parent_location (P : SweepParameters) (hP : LocalScales P)
    {u p Y : ℕ} (hp : p ∈ newlyDeletedPrimes P u Y) :
    ∃ G, Eligible P (sweepStates P u) (P.start + u) G ∧
      (associatedLocation P u G : ℝ) ≤
        (Y : ℝ) + P.gapScale (2 * Y) + P.connectorScale (2 * Y) ∧
      P.start + u ≤ 2 * Y := by
  obtain ⟨hpI, hprime, hkept, hdel⟩ := mem_filter.mp hp
  have hpY : p ≤ Y := (mem_Icc.mp hpI).2
  have hstage := sweep_new_deletion_lower P hP hkept hdel
  have hw := hP.window_small (P.start + u) (by omega)
  have hpy' : (p : ℝ) ≤ Y := Nat.cast_le.mpr hpY
  have htY : P.start + u ≤ 2 * Y := by
    have : ((P.start + u : ℕ) : ℝ) ≤ 2 * Y := by
      have : (0 : ℝ) ≤ (P.start + u : ℕ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  have hsel : ∃ G, Eligible P (sweepStates P u) (P.start + u) G := by
    by_contra h
    apply hdel
    simpa only [sweepKept, sweepStates, sweepStep, dif_neg h] using hkept
  let G := hsel.choose
  have hg : Eligible P (sweepStates P u) (P.start + u) G := hsel.choose_spec
  have hbefore := old_regions_before_new_gap (sweepStates_invariants P u).2.2
    (hg.2.2.1 _ hg.2.1) hg.2.1
  have hdel' : p ∉ listKept P.start
      (insertRight P.connectorScale G.toPrimeRegion (sweepStates P u)) := by
    simpa only [sweepKept, sweepStates, sweepStep, dif_pos hsel] using hdel
  have hconn := insertRight_new_deletion hbefore hkept hdel'
  have hleft : (G.left : ℝ) + 1 ≤ (Y : ℝ) + P.connectorScale (2 * Y) := by
    rcases hconn with hin | ⟨R, tail, hstate, hm, hrp, _⟩
    · exact False.elim (G.no_prime p hin.1 hin.2 hprime)
    · have hRt : R.left + 1 ≤ P.start + u := by
        have := (sweepStates_invariants P u).2.2 R (by simp [hstate])
        omega
      have hscale := hP.connector_mono (hRt.trans htY)
      have hrp' : (R.right : ℝ) ≤ p := Nat.cast_le.mpr hrp
      linarith
  refine ⟨G, hg, ?_, htY⟩
  by_cases hlong : P.gapScale G.left ≤ G.width
  · rw [associatedLocation, if_pos hlong]
    have hgap := hP.gap_pos (2 * Y) (by omega)
    linarith
  · rw [associatedLocation, if_neg hlong]
    have hshort : G.width < P.gapScale G.left := lt_of_not_ge hlong
    have hmono := hP.gap_mono (hg.2.1.1.le.trans htY)
    have htr : ((P.start + u : ℕ) : ℝ) < G.right := Nat.cast_lt.mpr hg.2.1.2
    unfold PrimeGap.width at hshort
    linarith

end Erdos421
