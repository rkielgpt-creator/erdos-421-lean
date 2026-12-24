module

public import Erdos421.Sweep
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


@[expose] public section

namespace Erdos421
open Finset
open scoped Classical

noncomputable def newlyDeletedPrimes (P : SweepParameters) (u N : ℕ) : Finset ℕ := by
  classical
  exact (Icc P.start N).filter (fun p => p.Prime ∧ p ∈ sweepKept P u ∧ p ∉ sweepKept P (u + 1))

noncomputable def deletedPrimesAt (P : SweepParameters) (u N : ℕ) : Finset ℕ := by
  classical
  exact (Icc P.start N).filter (fun p => p.Prime ∧ p ∉ sweepKept P u)

noncomputable def finalDeletedPrimes (P : SweepParameters) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc P.start N).filter (fun p => p.Prime ∧ p ∉ sweepFinal P)

noncomputable def primaryTimes (P : SweepParameters) (U : ℕ) : Finset ℕ := by
  classical
  exact (range U).filter (fun u => ∃ G, Eligible P (sweepStates P u) (P.start + u) G)

/-- Prime interiors cannot delete primes. Each new prime deletion is charged to
one connector, whose number of integer points is at most its scale. -/
theorem newly_deleted_primes_bound (P : SweepParameters) (hmono : Monotone P.connectorScale)
    (u N : ℕ) :
    (newlyDeletedPrimes P u N).card ≤
      if ∃ G, Eligible P (sweepStates P u) (P.start + u) G
      then ⌈P.connectorScale (P.start + u)⌉₊ else 0 := by
  classical
  by_cases hsel : ∃ G, Eligible P (sweepStates P u) (P.start + u) G
  · rw [if_pos hsel]
    let G := hsel.choose
    have hg : Eligible P (sweepStates P u) (P.start + u) G := hsel.choose_spec
    have hbefore := old_regions_before_new_gap (sweepStates_invariants P u).2.2
      (hg.2.2.1 _ hg.2.1) hg.2.1
    have hconnector : ∀ p ∈ newlyDeletedPrimes P u N, ∃ R tail,
        sweepStates P u = R :: tail ∧
        (G.left : ℝ) + 1 - R.right ≤ P.connectorScale (R.left + 1) ∧
        R.right ≤ p ∧ p ≤ G.left := by
      intro p hp
      obtain ⟨_, hprime, hkept, hdel⟩ := mem_filter.mp hp
      have hdel' : p ∉ listKept P.start (insertRight P.connectorScale G.toPrimeRegion
          (sweepStates P u)) := by
        simpa only [sweepKept, sweepStates, sweepStep, dif_pos hsel] using hdel
      rcases insertRight_new_deletion hbefore hkept hdel' with hin | hc
      · exact False.elim (G.no_prime p hin.1 hin.2 hprime)
      · exact hc
    by_cases hempty : (newlyDeletedPrimes P u N).Nonempty
    · obtain ⟨p, hp⟩ := hempty
      obtain ⟨R, tail, hstate, hmerge, _, _⟩ := hconnector p hp
      have hsub : newlyDeletedPrimes P u N ⊆ Icc R.right G.left := by
        intro q hq
        obtain ⟨Q, tail', heq, _, hQq, hqG⟩ := hconnector q hq
        have hQR : Q = R := (List.cons.inj (heq.symm.trans hstate)).1
        subst Q
        exact mem_Icc.mpr ⟨hQq, hqG⟩
      have hRG := hbefore R (by simp [hstate])
      have hRt : R.left + 1 ≤ P.start + u := by have := R.ordered; have := hg.2.1.1; omega
      have hscale := hmono hRt
      have hcard : ((Icc R.right G.left).card : ℝ) ≤ P.connectorScale (P.start + u) := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : R.right ≤ G.left + 1), Nat.cast_add, Nat.cast_one]
        linarith
      exact (card_le_card hsub).trans (Nat.cast_le.mp (hcard.trans (Nat.le_ceil _)))
    · simp only [not_nonempty_iff_eq_empty.mp hempty, card_empty, Nat.zero_le]
  · rw [if_neg hsel]
    have hempty : newlyDeletedPrimes P u N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_, _, hkept, hdel⟩ := mem_filter.mp hp
      apply hdel
      simpa only [sweepKept, sweepStates, sweepStep, dif_neg hsel] using hkept
    simp [hempty]

theorem deleted_primes_step (P : SweepParameters) (u N : ℕ) :
    (deletedPrimesAt P (u + 1) N).card =
      (deletedPrimesAt P u N).card + (newlyDeletedPrimes P u N).card := by
  classical
  have heq : deletedPrimesAt P (u + 1) N = deletedPrimesAt P u N ∪ newlyDeletedPrimes P u N := by
    ext p
    simp only [deletedPrimesAt, newlyDeletedPrimes, mem_union, mem_filter]
    have hm : p ∈ sweepKept P (u + 1) → p ∈ sweepKept P u := fun hp => sweepKept_antitone P (Nat.le_succ u) hp
    tauto
  have hd : Disjoint (deletedPrimesAt P u N) (newlyDeletedPrimes P u N) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_filter.mp hp).2.2 (mem_filter.mp hp').2.2.1
  rw [heq, card_union_of_disjoint hd]

/-- Cumulative connector accounting, with the actual primary selections of the
sweep as the charging set. No bound on that charging set is assumed here. -/
theorem deleted_primes_primary_budget (P : SweepParameters) (hmono : Monotone P.connectorScale)
    (U N T : ℕ) (hT : P.start + U ≤ T) :
    (deletedPrimesAt P U N).card ≤ (primaryTimes P U).card * ⌈P.connectorScale T⌉₊ := by
  classical
  induction U with
  | zero =>
    have hempty : deletedPrimesAt P 0 N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpI, _, hdel⟩ := mem_filter.mp hp
      apply hdel
      exact ⟨(mem_Icc.mp hpI).1, by simp [sweepStates]⟩
    simp [hempty, primaryTimes]
  | succ U ih =>
    have ih := ih (by omega)
    have hstep := newly_deleted_primes_bound P hmono U N
    have hscale := Nat.ceil_le_ceil (hmono (show P.start + U ≤ T by omega))
    rw [deleted_primes_step]
    by_cases hsel : ∃ G, Eligible P (sweepStates P U) (P.start + U) G
    · have hcard : (primaryTimes P (U + 1)).card = (primaryTimes P U).card + 1 := by
        simp [primaryTimes, range_add_one, filter_insert, hsel]
      rw [hcard, Nat.add_mul, one_mul]
      rw [if_pos hsel] at hstep
      omega
    · have hcard : primaryTimes P (U + 1) = primaryTimes P U := by
        simp [primaryTimes, range_add_one, filter_insert, hsel]
      rw [hcard]
      rw [if_neg hsel] at hstep
      omega

theorem final_deleted_primes_eq_stable_state (P : SweepParameters) (hP : LocalScales P)
    (U N : ℕ) (hN : (N : ℝ) < ((P.start + U : ℕ) : ℝ) - P.window (P.start + U)) :
    finalDeletedPrimes P N = deletedPrimesAt P U N := by
  classical
  ext p
  simp only [finalDeletedPrimes, deletedPrimesAt, mem_filter]
  by_cases hp : p ∈ Icc P.start N
  · have hcut := (Nat.cast_le.mpr (mem_Icc.mp hp).2).trans_lt hN
    simp only [hp, true_and, sweep_stability P hP hcut]
  · simp only [hp, false_and]

theorem final_deleted_primes_primary_budget (P : SweepParameters) (hP : LocalScales P)
    (U N T : ℕ) (hT : P.start + U ≤ T)
    (hN : (N : ℝ) < ((P.start + U : ℕ) : ℝ) - P.window (P.start + U)) :
    (finalDeletedPrimes P N).card ≤ (primaryTimes P U).card * ⌈P.connectorScale T⌉₊ := by
  rw [final_deleted_primes_eq_stable_state P hP U N hN]
  exact deleted_primes_primary_budget P hP.connector_mono U N T hT

end Erdos421
