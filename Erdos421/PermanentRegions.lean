module

public import Erdos421.Sweep
public import Mathlib.Data.Finset.Union


@[expose] public section

namespace Erdos421
open Finset

/-- A region that occurs in the actual sweep and whose two endpoints survive. -/
def PermanentRegion (P : SweepParameters) (R : PrimeRegion) : Prop :=
  (∃ u, R ∈ sweepStates P u) ∧ R.left ∈ sweepFinal P ∧ R.right ∈ sweepFinal P

theorem insertRight_preserves_region_of_right_kept {Λ : ℕ → ℝ} {n₀ : ℕ}
    {S : List PrimeRegion} {G R : PrimeRegion} (hbefore : Before S G)
    (hR : R ∈ S) (hkept : R.right ∈ listKept n₀ (insertRight Λ G S)) :
    R ∈ insertRight Λ G S := by
  classical
  cases S with
  | nil => simp at hR
  | cons Q tail =>
    by_cases hm : (G.left : ℝ) + 1 - Q.right ≤ Λ (Q.left + 1)
    · rcases List.mem_cons.mp hR with hR | hR
      · subst R
        have hQG := hbefore Q (by simp)
        have hin : (Q.hull G).Contains Q.right := by
          constructor
          · simpa only [hull_left hQG] using Q.ordered
          · rw [hull_right hQG]
            exact lt_of_le_of_lt hQG G.ordered
        exact False.elim (hkept.2 (Q.hull G) (by simp [insertRight, hm]) hin)
      · simp [insertRight, hm, hR]
    · simp [insertRight, hm, hR]

theorem sweepStep_preserves_region_of_right_kept (P : SweepParameters)
    {t : ℕ} {S : List PrimeRegion} {R : PrimeRegion}
    (hstarted : ∀ Q ∈ S, Q.left < t) (hR : R ∈ S)
    (hkept : R.right ∈ listKept P.start (sweepStep P t S)) :
    R ∈ sweepStep P t S := by
  classical
  by_cases h : ∃ G, Eligible P S t G
  · rw [sweepStep, dif_pos h] at hkept ⊢
    have hs := h.choose_spec
    exact insertRight_preserves_region_of_right_kept
      (old_regions_before_new_gap hstarted (hs.2.2.1 t hs.2.1) hs.2.1) hR hkept
  · simpa only [sweepStep, dif_neg h] using hR

theorem sweep_region_persists (P : SweepParameters) {R : PrimeRegion} {u v : ℕ}
    (hR : R ∈ sweepStates P u) (hfinal : R.right ∈ sweepFinal P) (huv : u ≤ v) :
    R ∈ sweepStates P v := by
  induction v, huv using Nat.le_induction with
  | base => exact hR
  | succ v huv ih =>
    exact sweepStep_preserves_region_of_right_kept P (sweepStates_invariants P v).2.2
      ih (hfinal (v + 1))

theorem permanent_region_deleted (P : SweepParameters) {R : PrimeRegion}
    (hR : PermanentRegion P R) {n : ℕ} (hn : R.Contains n) : n ∉ sweepFinal P := by
  obtain ⟨u, hu⟩ := hR.1
  intro hfinal
  exact (hfinal u).2 R hu hn

theorem low_region_permanent (P : SweepParameters) (hP : LocalScales P)
    {R : PrimeRegion} {u : ℕ} (hR : R ∈ sweepStates P u)
    (hbelow : (R.right : ℝ) < ((P.start + u : ℕ) : ℝ) - P.window (P.start + u)) :
    PermanentRegion P R := by
  have hend := sweepStates_endpoints_kept P u R hR
  refine ⟨⟨u, hR⟩, ?_, (sweep_stability P hP hbelow).mp hend.2⟩
  exact (sweep_stability P hP ((Nat.cast_lt.mpr R.ordered).trans hbelow)).mp hend.1

theorem permanent_regions_common_state (P : SweepParameters) {R Q : PrimeRegion}
    (hR : PermanentRegion P R) (hQ : PermanentRegion P Q) :
    ∃ u, R ∈ sweepStates P u ∧ Q ∈ sweepStates P u := by
  obtain ⟨u, hu⟩ := hR.1
  obtain ⟨v, hv⟩ := hQ.1
  exact ⟨max u v, sweep_region_persists P hu hR.2.2 (le_max_left _ _),
    sweep_region_persists P hv hQ.2.2 (le_max_right _ _)⟩

theorem permanent_regions_eq_of_common_point (P : SweepParameters) {R Q : PrimeRegion}
    (hR : PermanentRegion P R) (hQ : PermanentRegion P Q) {n : ℕ}
    (hnR : R.Contains n) (hnQ : Q.Contains n) : R = Q := by
  have hlR := permanent_region_deleted P hQ (n := R.left)
  have hrR := permanent_region_deleted P hQ (n := R.right)
  have hlQ := permanent_region_deleted P hR (n := Q.left)
  have hrQ := permanent_region_deleted P hR (n := Q.right)
  have h1 : ¬ Q.Contains R.left := fun h => hlR h hR.2.1
  have h2 : ¬ Q.Contains R.right := fun h => hrR h hR.2.2
  have h3 : ¬ R.Contains Q.left := fun h => hlQ h hQ.2.1
  have h4 : ¬ R.Contains Q.right := fun h => hrQ h hQ.2.2
  apply PrimeRegion.ext_endpoints
  all_goals
    unfold PrimeRegion.Contains at *
    omega

theorem permanent_regions_disjoint (P : SweepParameters) {R Q : PrimeRegion}
    (hR : PermanentRegion P R) (hQ : PermanentRegion P Q) (hne : R ≠ Q) :
    Disjoint (Ioo R.left R.right) (Ioo Q.left Q.right) := by
  apply disjoint_left.mpr
  intro n hnR hnQ
  exact hne (permanent_regions_eq_of_common_point P hR hQ (mem_Ioo.mp hnR) (mem_Ioo.mp hnQ))

/-- The disjoint-interior budget for any finite collection of permanent regions
contained below a cutoff. Shared kept endpoints do not enter the budget. -/
theorem permanent_region_interior_budget (P : SweepParameters) (S : Finset PrimeRegion)
    (N : ℕ) (hperm : ∀ R ∈ S, PermanentRegion P R) (hright : ∀ R ∈ S, R.right ≤ N) :
    ∑ R ∈ S, (R.right - R.left - 1) ≤ N := by
  classical
  have hdis : ∀ R ∈ S, ∀ Q ∈ S, R ≠ Q → Disjoint (Ioo R.left R.right) (Ioo Q.left Q.right) :=
    fun R hR Q hQ hne => permanent_regions_disjoint P (hperm R hR) (hperm Q hQ) hne
  have hcard := card_biUnion hdis
  have hsub : S.biUnion (fun R => Ioo R.left R.right) ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨R, hR, hnR⟩ := mem_biUnion.mp hn
    obtain ⟨hl, hr⟩ := mem_Ioo.mp hnR
    exact mem_Icc.mpr ⟨by omega, hr.le.trans (hright R hR)⟩
  have hle := card_le_card hsub
  rw [hcard] at hle
  simpa only [Nat.card_Ioo, Nat.card_Icc, Nat.add_sub_cancel] using hle

/-- The paper's `N/T` bound for large permanent regions. -/
theorem large_permanent_region_count (P : SweepParameters) (S : Finset PrimeRegion)
    (N : ℕ) (T : ℝ) (hperm : ∀ R ∈ S, PermanentRegion P R)
    (hright : ∀ R ∈ S, R.right ≤ N)
    (hlarge : ∀ R ∈ S, T ≤ ((R.right - R.left - 1 : ℕ) : ℝ)) :
    (S.card : ℝ) * T ≤ N := by
  have hbudget : (∑ R ∈ S, ((R.right - R.left - 1 : ℕ) : ℝ)) ≤ N :=
    by exact_mod_cast permanent_region_interior_budget P S N hperm hright
  have hsum := sum_le_sum hlarge
  simpa only [sum_const, nsmul_eq_mul] using hsum.trans hbudget

/-- Type II certificates below the moving cutoff are already blocks of the
final set, so subsequent deletions cannot alter their run decomposition. -/
theorem typeTwo_is_final_block (P : SweepParameters) (hP : LocalScales P)
    {u : ℕ} {B : Finset ℕ}
    (hB : CertificateTypeTwo P (sweepStates P u) (P.start + u) B) :
    IsBlock (sweepFinal P) B := by
  refine ⟨hB.1.1, ?_, ?_⟩
  · intro n hn
    exact (sweep_stability P hP (hB.2 n hn)).mp (hB.1.2.1 n hn)
  · intro a ha b hb n hn han hnb
    exact hB.1.2.2 a ha b hb n (hn u) han hnb

end Erdos421
