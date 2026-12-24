module

public import Erdos421.Closure
public import Erdos421.Stability


@[expose] public section

/-!
The deletion algorithm, including both certificate types. The scales remain
parameters here; subsequent analytic arguments must instantiate them and prove
that the final deleted set has density zero.
-/

namespace Erdos421
open Finset

structure SweepParameters where
  start : ℕ
  gapScale : ℕ → ℝ
  connectorScale : ℕ → ℝ
  window : ℕ → ℝ

def PrimeGap.width (G : PrimeGap) : ℝ := (G.right : ℝ) - G.left

def OrdinaryInterval (B : Finset ℕ) : Prop :=
  ∃ a b, a ≤ b ∧ B = Icc a b

def CertificateTypeOne (P : SweepParameters) (t : ℕ) (B : Finset ℕ) : Prop :=
  OrdinaryInterval B ∧ ∃ G : PrimeGap, G.width < P.gapScale t ∧
    ∀ n ∈ B, G.Contains n

def CertificateTypeTwo (P : SweepParameters) (S : List PrimeRegion)
    (t : ℕ) (B : Finset ℕ) : Prop :=
  IsBlock (listKept P.start S) B ∧ ∀ n ∈ B, (n : ℝ) < (t : ℝ) - P.window t

def SweepCertificate (P : SweepParameters) (S : List PrimeRegion)
    (t : ℕ) (G : PrimeGap) : Prop :=
  ∃ B : Finset ℕ, ∃ c : ℕ, c ≤ t ∧ G.Contains c ∧
    (∀ n ∈ B, 2 ≤ n ∧ n < c) ∧ product B = product (Icc c t) ∧
    (CertificateTypeOne P t B ∨ CertificateTypeTwo P S t B)

/-- Automatic and certificate selections have the same containing gap. Therefore
the disjunction implements the automatic check's priority at the level of states. -/
def Eligible (P : SweepParameters) (S : List PrimeRegion) (t : ℕ)
    (G : PrimeGap) : Prop :=
  P.start ≤ G.left ∧ G.Contains t ∧ G.Intact (listKept P.start S) ∧
    (P.gapScale G.left ≤ G.width ∨ SweepCertificate P S t G)

theorem eligible_unique {P : SweepParameters} {S : List PrimeRegion} {t : ℕ}
    {G H : PrimeGap} (hG : Eligible P S t G) (hH : Eligible P S t H) : G = H :=
  PrimeGap.eq_of_common_point hG.2.1 hH.2.1

noncomputable def sweepStep (P : SweepParameters) (t : ℕ)
    (S : List PrimeRegion) : List PrimeRegion := by
  classical
  exact if h : ∃ G, Eligible P S t G then
    insertRight P.connectorScale h.choose.toPrimeRegion S else S

/-- State immediately before stage `start + u`; state 0 follows the finite initial deletion. -/
noncomputable def sweepStates (P : SweepParameters) : ℕ → List PrimeRegion
  | 0 => []
  | u + 1 => sweepStep P (P.start + u) (sweepStates P u)

noncomputable def sweepKept (P : SweepParameters) (u : ℕ) : Set ℕ :=
  listKept P.start (sweepStates P u)

noncomputable def sweepFinal (P : SweepParameters) : Set ℕ := finalKept (sweepKept P)

theorem sweepStep_antitone (P : SweepParameters) (t : ℕ) (S : List PrimeRegion) :
    listKept P.start (sweepStep P t S) ⊆ listKept P.start S := by
  classical
  by_cases h : ∃ G, Eligible P S t G
  · simpa only [sweepStep, dif_pos h] using
      (insertRight_kept_antitone (Λ := P.connectorScale) (G := h.choose.toPrimeRegion)
        (n₀ := P.start) (S := S))
  · simp only [sweepStep, dif_neg h, Set.Subset.rfl]

theorem sweepStep_deletes_index (P : SweepParameters) {t : ℕ} {S : List PrimeRegion}
    (h : ∃ G, Eligible P S t G) : t ∉ listKept P.start (sweepStep P t S) := by
  classical
  simpa only [sweepStep, dif_pos h] using
    (insertRight_deletes_gap (Λ := P.connectorScale) (S := S) (n₀ := P.start)
      (G := h.choose.toPrimeRegion) h.choose_spec.2.1)

theorem sweepStep_closed (P : SweepParameters) {t : ℕ} {S : List PrimeRegion}
    (hclosed : Closed P.connectorScale S) (hstarted : ∀ R ∈ S, R.left < t) :
    Closed P.connectorScale (sweepStep P t S) := by
  classical
  by_cases h : ∃ G, Eligible P S t G
  · rw [sweepStep, dif_pos h]
    have hs := h.choose_spec
    exact insertRight_closed hclosed
      (old_regions_before_new_gap hstarted (hs.2.2.1 t hs.2.1) hs.2.1)
  · simpa only [sweepStep, dif_neg h] using hclosed

theorem sweepStep_starts (P : SweepParameters) {t : ℕ} {S : List PrimeRegion}
    (hstarted : ∀ R ∈ S, R.left < t) :
    ∀ R ∈ sweepStep P t S, R.left < t + 1 := by
  classical
  by_cases h : ∃ G, Eligible P S t G
  · rw [sweepStep, dif_pos h]
    intro R hR
    have := insertRight_starts (Λ := P.connectorScale) hstarted h.choose_spec.2.1.1 R hR
    omega
  · simpa only [sweepStep, dif_neg h] using
      (fun R hR => lt_trans (hstarted R hR) (Nat.lt_succ_self t))

theorem sweepStep_above_cutoff (P : SweepParameters) {t : ℕ} {S : List PrimeRegion}
    (hstart : ∀ R ∈ S, P.start ≤ R.left) :
    ∀ R ∈ sweepStep P t S, P.start ≤ R.left := by
  classical
  by_cases h : ∃ G, Eligible P S t G
  · rw [sweepStep, dif_pos h]
    exact insertRight_above_cutoff hstart h.choose_spec.1
  · simpa only [sweepStep, dif_neg h] using hstart

theorem sweepStates_invariants (P : SweepParameters) (u : ℕ) :
    Closed P.connectorScale (sweepStates P u) ∧
    (∀ R ∈ sweepStates P u, P.start ≤ R.left) ∧
    (∀ R ∈ sweepStates P u, R.left < P.start + u) := by
  induction u with
  | zero => simp [sweepStates, Closed]
  | succ u ih =>
    exact ⟨sweepStep_closed P ih.1 ih.2.2,
      sweepStep_above_cutoff P ih.2.1,
      by simpa only [sweepStates, Nat.add_assoc] using sweepStep_starts P ih.2.2⟩

theorem sweepStates_endpoints_kept (P : SweepParameters) (u : ℕ) :
    EndpointsKept P.start {R | R ∈ sweepStates P u} :=
  closed_endpoints_kept (sweepStates_invariants P u).1
    (sweepStates_invariants P u).2.1

theorem sweepKept_antitone (P : SweepParameters) : Antitone (sweepKept P) := by
  apply antitone_nat_of_succ_le
  intro u
  exact sweepStep_antitone P (P.start + u) (sweepStates P u)

/-- Once the sweep has passed the first interior integer of a long gap, that
gap is no longer intact. This proves the automatic deletion rule is exhaustive. -/
theorem long_gap_not_intact_after_visit (P : SweepParameters) (h3 : 3 ≤ P.start)
    (u : ℕ) (G : PrimeGap) (hstart : P.start ≤ G.left)
    (hlong : P.gapScale G.left ≤ G.width) (hvisit : G.left + 1 < P.start + u) :
    ¬ G.Intact (sweepKept P u) := by
  induction u with
  | zero => omega
  | succ u ih =>
    intro hintact
    have hprevious : G.Intact (sweepKept P u) := fun n hn =>
      sweepKept_antitone P (Nat.le_succ u) (hintact n hn)
    by_cases hprev : G.left + 1 < P.start + u
    · exact ih hprev hprevious
    · have heq : G.left + 1 = P.start + u := by omega
      have hwidth := primes_not_consecutive G.left_prime G.right_prime
        (h3.trans hstart) G.ordered
      have ht : G.Contains (P.start + u) := by
        constructor <;> omega
      have helig : Eligible P (sweepStates P u) (P.start + u) G :=
        ⟨hstart, ht, hprevious, Or.inl hlong⟩
      exact sweepStep_deletes_index P ⟨G, helig⟩ (hintact _ ht)

theorem automatic_first_index (P : SweepParameters) (h3 : 3 ≤ P.start)
    {u : ℕ} {G : PrimeGap} (hstart : P.start ≤ G.left)
    (ht : G.Contains (P.start + u)) (hintact : G.Intact (sweepKept P u))
    (hlong : P.gapScale G.left ≤ G.width) : P.start + u = G.left + 1 := by
  have hnot := long_gap_not_intact_after_visit P h3 u G hstart hlong
  have hle : P.start + u ≤ G.left + 1 := by
    by_contra h
    exact hnot (by omega) hintact
  have := ht.1
  omega

/-- Only elementary scale conditions are used in the local and structural proofs.
Their eventual validity for the manuscript's concrete scales is a separate goal. -/
structure LocalScales (P : SweepParameters) : Prop where
  start_prime : P.start.Prime
  start_three : 3 ≤ P.start
  gap_mono : Monotone P.gapScale
  gap_pos : ∀ t, P.start ≤ t → 0 < P.gapScale t
  connector_mono : Monotone P.connectorScale
  connector_nonneg : ∀ t, P.start ≤ t → 0 ≤ P.connectorScale t
  window_connector : ∀ t, P.start ≤ t → P.connectorScale t ≤ P.window t
  window_gap : ∀ t, P.start ≤ t → P.gapScale t + P.connectorScale t ≤ P.window t
  cutoff_mono : Monotone (fun u : ℕ => (P.start + u : ℕ) - (P.window (P.start + u) : ℝ))
  cutoff_unbounded : ∀ n : ℕ, ∃ u : ℕ, (n : ℝ) < (P.start + u : ℕ) - (P.window (P.start + u) : ℝ)
  gap_small : ∀ t, P.start ≤ t → P.gapScale t ≤ (t : ℝ) / 2000
  window_small : ∀ t, P.start ≤ t → P.window t ≤ (t : ℝ) / 2000

theorem sweep_new_deletion_lower (P : SweepParameters) (hP : LocalScales P)
    {u n : ℕ} (hn : n ∈ sweepKept P u) (hdel : n ∉ sweepKept P (u + 1)) :
    ((P.start + u : ℕ) : ℝ) - P.window (P.start + u) ≤ n := by
  classical
  let t := P.start + u
  let S := sweepStates P u
  have htstart : P.start ≤ t := Nat.le_add_right _ _
  change n ∉ listKept P.start (sweepStep P t S) at hdel
  by_cases h : ∃ G, Eligible P S t G
  · rw [sweepStep, dif_pos h] at hdel
    let G := h.choose
    have hs : Eligible P S t G := h.choose_spec
    have hbefore : Before S G.toPrimeRegion := old_regions_before_new_gap
      (sweepStates_invariants P u).2.2 (hs.2.2.1 t hs.2.1) hs.2.1
    by_cases hlong : P.gapScale G.left ≤ G.width
    · have hfirst := automatic_first_index P hP.start_three hs.1 hs.2.1 hs.2.2.1 hlong
      have hbase : (t : ℝ) - 0 ≤ (G.left : ℝ) + 1 := by
        have : t = G.left + 1 := hfirst
        simp only [this, Nat.cast_add, Nat.cast_one, sub_zero, le_refl]
      have hloc := (insertRight_locality hP.connector_mono hbefore hs.2.1 hbase
        (hP.connector_nonneg t htstart) hn hdel).1
      have hW := hP.window_connector t htstart
      change (t : ℝ) - P.window t ≤ n
      linarith
    · have hsmall : G.width < P.gapScale G.left := lt_of_not_ge hlong
      have hscale := hP.gap_mono (Nat.le_of_lt hs.2.1.1)
      have htr : (t : ℝ) < G.right := by exact_mod_cast hs.2.1.2
      have hbase : (t : ℝ) - P.gapScale t ≤ (G.left : ℝ) + 1 := by
        dsimp only [PrimeGap.width] at hsmall
        linarith
      have hloc := (insertRight_locality hP.connector_mono hbefore hs.2.1 hbase
        (hP.connector_nonneg t htstart) hn hdel).1
      have hW := hP.window_gap t htstart
      change (t : ℝ) - P.window t ≤ n
      linarith
  · rw [sweepStep, dif_neg h] at hdel
    exact False.elim (hdel hn)

theorem sweep_stability (P : SweepParameters) (hP : LocalScales P) {u n : ℕ}
    (hn : (n : ℝ) < ((P.start + u : ℕ) : ℝ) - P.window (P.start + u)) :
    n ∈ sweepKept P u ↔ n ∈ sweepFinal P := by
  apply stable_below_cutoff (sweepKept_antitone P) hP.cutoff_mono _ hn
  intro v m hm hkept
  by_contra hdel
  have := sweep_new_deletion_lower P hP hkept hdel
  linarith

theorem final_block_current (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {u : ℕ}
    (hbound : ∀ n ∈ B, (n : ℝ) < ((P.start + u : ℕ) : ℝ) - P.window (P.start + u)) :
    IsBlock (sweepKept P u) B := by
  refine ⟨hB.1, fun n hn => hB.2.1 n hn u, ?_⟩
  intro a ha b hb n hn han hnb
  apply hB.2.2 a ha b hb n _ han hnb
  apply (sweep_stability P hP _).mp hn
  exact (Nat.cast_le.mpr hnb).trans_lt (hbound b hb)

theorem final_block_eventually_current (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) :
    ∃ u, IsBlock (sweepKept P u) B := by
  obtain ⟨u, hu⟩ := hP.cutoff_unbounded (B.max' hB.1)
  exact ⟨u, final_block_current P hP hB (fun n hn =>
    (Nat.cast_le.mpr (B.le_max' n hn)).trans_lt hu)⟩

theorem gap_intact_final_of_kept (P : SweepParameters) {G : PrimeGap}
    (hstart : P.start ≤ G.left) {n : ℕ} (hn : G.Contains n) (hk : n ∈ sweepFinal P) :
    G.Intact (sweepFinal P) := by
  intro m hm u
  exact gap_all_or_nothing hstart hn (hk u) m hm

theorem final_intact_gap_short (P : SweepParameters) (h3 : 3 ≤ P.start)
    {G : PrimeGap} (hstart : P.start ≤ G.left) (hintact : G.Intact (sweepFinal P)) :
    G.width < P.gapScale G.left := by
  by_contra h
  have hlong : P.gapScale G.left ≤ G.width := le_of_not_gt h
  exact long_gap_not_intact_after_visit P h3 (G.left + 2) G hstart hlong (by omega)
    (fun n hn => hintact n hn (G.left + 2))

end Erdos421
