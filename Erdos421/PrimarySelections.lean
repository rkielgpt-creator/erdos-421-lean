module

public import Erdos421.PrimeAccounting
public import Erdos421.GapFamilies


@[expose] public section

namespace Erdos421
open Finset

/-- An ordinary prime gap can be selected only once by the sweep. -/
theorem eligible_times_equal (P : SweepParameters) {u v : ℕ} {G : PrimeGap}
    (hu : Eligible P (sweepStates P u) (P.start + u) G)
    (hv : Eligible P (sweepStates P v) (P.start + v) G) : u = v := by
  have hnot : ∀ a b : ℕ, a < b →
      Eligible P (sweepStates P a) (P.start + a) G →
      Eligible P (sweepStates P b) (P.start + b) G → False := by
    intro a b hab ha hb
    have hkept := hb.2.2.1 (P.start + a) ha.2.1
    have hafter := sweepKept_antitone P (show a + 1 ≤ b by omega) hkept
    exact sweepStep_deletes_index P ⟨G, ha⟩ hafter
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hnot u v h hu hv
  · exact hnot v u h hv hu

/-- The finite family of actual primary gaps selected before state `U`. -/
noncomputable def primaryGapsBefore (P : SweepParameters) (U : ℕ) : Finset PrimeGap := by
  classical
  exact (gapsThrough (P.start + U)).filter
    (fun G => ∃ u < U, Eligible P (sweepStates P u) (P.start + u) G)

theorem mem_primaryGapsBefore (P : SweepParameters) (U : ℕ) (G : PrimeGap) :
    G ∈ primaryGapsBefore P U ↔ ∃ u < U, Eligible P (sweepStates P u) (P.start + u) G := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    obtain ⟨u, hu, hg⟩ := h
    have hgU : G.left ≤ P.start + U := by have := hg.2.1.1; omega
    exact mem_filter.mpr ⟨mem_gapsThrough.mpr hgU, u, hu, hg⟩

theorem primaryGapsBefore_card (P : SweepParameters) (U : ℕ) :
    (primaryGapsBefore P U).card = (primaryTimes P U).card := by
  classical
  let pick : (u : ℕ) → u ∈ primaryTimes P U → PrimeGap :=
    fun u hu => ((mem_filter.mp hu).2).choose
  have hpick : ∀ u (hu : u ∈ primaryTimes P U),
      Eligible P (sweepStates P u) (P.start + u) (pick u hu) :=
    fun u hu => ((mem_filter.mp hu).2).choose_spec
  symm
  apply card_bij pick
  · intro u hu
    exact (mem_primaryGapsBefore P U _).mpr ⟨u, mem_range.mp (mem_filter.mp hu).1, hpick u hu⟩
  · intro u hu v hv heq
    exact eligible_times_equal P (heq ▸ hpick u hu) (hpick v hv)
  · intro G hG
    obtain ⟨u, hu, helig⟩ := (mem_primaryGapsBefore P U G).mp hG
    have humem : u ∈ primaryTimes P U := mem_filter.mpr ⟨mem_range.mpr hu, G, helig⟩
    exact ⟨u, humem, eligible_unique (hpick u humem) helig⟩

theorem primaryGapsBefore_mono (P : SweepParameters) : Monotone (primaryGapsBefore P) := by
  intro U V hUV G hG
  obtain ⟨u, hu, hg⟩ := (mem_primaryGapsBefore P U G).mp hG
  exact (mem_primaryGapsBefore P V G).mpr ⟨u, hu.trans_le hUV, hg⟩

theorem selected_short_gap_has_certificate (P : SweepParameters) {U : ℕ} {G : PrimeGap}
    (hG : G ∈ primaryGapsBefore P U) (hshort : G.width < P.gapScale G.left) :
    ∃ u < U, G.Intact (sweepKept P u) ∧
      SweepCertificate P (sweepStates P u) (P.start + u) G := by
  obtain ⟨u, hu, hg⟩ := (mem_primaryGapsBefore P U G).mp hG
  exact ⟨u, hu, hg.2.2.1, hg.2.2.2.resolve_left (not_le.mpr hshort)⟩

theorem selected_long_gap_first_visit (P : SweepParameters) (h3 : 3 ≤ P.start)
    {U : ℕ} {G : PrimeGap} (hG : G ∈ primaryGapsBefore P U)
    (hlong : P.gapScale G.left ≤ G.width) :
    ∃ u < U, P.start + u = G.left + 1 ∧
      Eligible P (sweepStates P u) (P.start + u) G := by
  obtain ⟨u, hu, hg⟩ := (mem_primaryGapsBefore P U G).mp hG
  exact ⟨u, hu, automatic_first_index P h3 hg.1 hg.2.1 hg.2.2.1 hlong, hg⟩

theorem final_deleted_primes_gap_budget (P : SweepParameters) (hP : LocalScales P)
    (U N T : ℕ) (hT : P.start + U ≤ T)
    (hN : (N : ℝ) < ((P.start + U : ℕ) : ℝ) - P.window (P.start + U)) :
    (finalDeletedPrimes P N).card ≤ (primaryGapsBefore P U).card * ⌈P.connectorScale T⌉₊ := by
  rw [primaryGapsBefore_card]
  exact final_deleted_primes_primary_budget P hP U N T hT hN

end Erdos421
