module

public import Erdos421.PrimaryLocations


@[expose] public section

namespace Erdos421
open Finset

theorem finally_deleted_has_first_step (P : SweepParameters) {n : ℕ}
    (hstart : P.start ≤ n) (hdel : n ∉ sweepFinal P) :
    ∃ u, n ∈ sweepKept P u ∧ n ∉ sweepKept P (u + 1) := by
  classical
  have hex : ∃ v, n ∉ sweepKept P v := by
    simpa only [sweepFinal, finalKept, Set.mem_setOf_eq, not_forall] using hdel
  let v := Nat.find hex
  have hv : n ∉ sweepKept P v := Nat.find_spec hex
  have hvpos : 0 < v := by
    by_contra h
    have hvzero : v = 0 := by omega
    rw [hvzero] at hv
    exact hv ⟨hstart, by simp [sweepStates]⟩
  have hprev : n ∈ sweepKept P (v - 1) := by
    by_contra h
    exact Nat.find_min hex (show v - 1 < v by omega) h
  exact ⟨v - 1, hprev, by simpa only [Nat.sub_add_cancel hvpos] using hv⟩

/-- Each step, wherever it occurs in time, deletes at most this many primes below
`Y`. A step after `2Y` cannot contribute any such prime. -/
theorem newly_deleted_primes_uniform_bound (P : SweepParameters) (hP : LocalScales P)
    (u Y : ℕ) : (newlyDeletedPrimes P u Y).card ≤ ⌈P.connectorScale (2 * Y)⌉₊ := by
  classical
  by_cases hnonempty : (newlyDeletedPrimes P u Y).Nonempty
  · obtain ⟨p, hp⟩ := hnonempty
    obtain ⟨G, hG, _, htime⟩ := deleted_prime_parent_location P hP hp
    have hbound := newly_deleted_primes_bound P hP.connector_mono u Y
    rw [if_pos ⟨G, hG⟩] at hbound
    exact hbound.trans (Nat.ceil_le_ceil (hP.connector_mono htime))
  · simp only [not_nonempty_iff_eq_empty.mp hnonempty, card_empty, Nat.zero_le]

/-- Deleted-prime accounting with the manuscript's actual location counting
function `H`, including the required short buffer. -/
theorem final_deleted_primes_buffered_bound (P : SweepParameters) (hP : LocalScales P)
    (Y Z : ℕ)
    (hZ : (Y : ℝ) + P.gapScale (2 * Y) + P.connectorScale (2 * Y) ≤ Z) :
    (finalDeletedPrimes P Y).card ≤ primaryCount P Z * ⌈P.connectorScale (2 * Y)⌉₊ := by
  classical
  have hsub : finalDeletedPrimes P Y ⊆
      (primaryEventsThrough P Z).biUnion (fun u => newlyDeletedPrimes P u Y) := by
    intro p hp
    obtain ⟨hpI, hprime, hdel⟩ := mem_filter.mp hp
    obtain ⟨u, hkept, hnew⟩ := finally_deleted_has_first_step P (mem_Icc.mp hpI).1 hdel
    have hpnew : p ∈ newlyDeletedPrimes P u Y := mem_filter.mpr ⟨hpI, hprime, hkept, hnew⟩
    obtain ⟨G, hG, hloc, _⟩ := deleted_prime_parent_location P hP hpnew
    have hlocZ : associatedLocation P u G ≤ Z := Nat.cast_le.mp (hloc.trans hZ)
    exact mem_biUnion.mpr ⟨u,
      (mem_primaryEventsThrough P hP.start_three Z u).mpr ⟨G, hG, hlocZ⟩, hpnew⟩
  calc
    _ ≤ ((primaryEventsThrough P Z).biUnion (fun u => newlyDeletedPrimes P u Y)).card := card_le_card hsub
    _ ≤ ∑ u ∈ primaryEventsThrough P Z, (newlyDeletedPrimes P u Y).card := card_biUnion_le
    _ ≤ ∑ _u ∈ primaryEventsThrough P Z, ⌈P.connectorScale (2 * Y)⌉₊ :=
      sum_le_sum (fun u _ => newly_deleted_primes_uniform_bound P hP u Y)
    _ = _ := by simp [primaryCount]

end Erdos421
