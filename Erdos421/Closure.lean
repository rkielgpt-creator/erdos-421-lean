module

public import Erdos421.Regions
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.Pairwise


@[expose] public section

namespace Erdos421

def PrimeRegion.hull (R Q : PrimeRegion) : PrimeRegion where
  left := min R.left Q.left
  right := max R.right Q.right
  left_prime := by
    by_cases h : R.left ≤ Q.left
    · simpa [min_eq_left h] using R.left_prime
    · simpa [min_eq_right (by omega : Q.left ≤ R.left)] using Q.left_prime
  right_prime := by
    by_cases h : R.right ≤ Q.right
    · simpa [max_eq_right h] using Q.right_prime
    · simpa [max_eq_left (by omega : Q.right ≤ R.right)] using R.right_prime
  ordered := lt_of_le_of_lt (min_le_left _ _)
    (lt_of_lt_of_le R.ordered (le_max_left _ _))

theorem hull_left {R Q : PrimeRegion} (h : R.right ≤ Q.left) :
    (R.hull Q).left = R.left := by
  exact min_eq_left (Nat.le_of_lt (lt_of_lt_of_le R.ordered h))

theorem hull_right {R Q : PrimeRegion} (h : R.right ≤ Q.left) :
    (R.hull Q).right = Q.right := by
  exact max_eq_right (le_trans h (Nat.le_of_lt Q.ordered))

theorem contains_hull_left {R Q : PrimeRegion} {n : ℕ} (hn : R.Contains n) :
    (R.hull Q).Contains n :=
  ⟨lt_of_le_of_lt (min_le_left _ _) hn.1,
    lt_of_lt_of_le hn.2 (le_max_left _ _)⟩

theorem contains_hull_right {R Q : PrimeRegion} {n : ℕ} (hn : Q.Contains n) :
    (R.hull Q).Contains n :=
  ⟨lt_of_le_of_lt (min_le_right _ _) hn.1,
    lt_of_lt_of_le hn.2 (le_max_right _ _)⟩

def Separated (Λ : ℕ → ℝ) (R Q : PrimeRegion) : Prop :=
  R.right ≤ Q.left ∧ Λ (R.left + 1) < (Q.left : ℝ) + 1 - R.right

/-- Regions are stored from right to left. Pairwise separation is equivalent to
the adjacent-region condition on an ordered family. -/
def Closed (Λ : ℕ → ℝ) (S : List PrimeRegion) : Prop :=
  S.Pairwise (fun Q R => Separated Λ R Q)

def listKept (n₀ : ℕ) (S : List PrimeRegion) : Set ℕ :=
  regionKept n₀ {R | R ∈ S}

def Before (S : List PrimeRegion) (G : PrimeRegion) : Prop :=
  ∀ R ∈ S, R.right ≤ G.left

noncomputable def insertRight (Λ : ℕ → ℝ) (G : PrimeRegion)
    (S : List PrimeRegion) : List PrimeRegion := by
  classical
  exact match S with
  | [] => [G]
  | R :: tail =>
    if (G.left : ℝ) + 1 - R.right ≤ Λ (R.left + 1)
    then R.hull G :: tail else G :: R :: tail

/-- In a left-to-right sweep, a new intact gap has no pre-existing region to its
right. Every old region began before the current index. Thus the paper's
simultaneous two-sided closure reduces to `insertRight` on reachable states. -/
theorem old_regions_before_new_gap {n₀ t : ℕ} {S : List PrimeRegion}
    {G : PrimeGap} (hstarted : ∀ R ∈ S, R.left < t)
    (ht : t ∈ listKept n₀ S) (hG : G.Contains t) : Before S G.toPrimeRegion := by
  intro R hR
  have hRt : R.right ≤ t := by
    have hnot := ht.2 R hR
    have := hstarted R hR
    change ¬ (R.left < t ∧ t < R.right) at hnot
    omega
  by_contra h
  exact G.no_prime R.right (by omega) (lt_of_le_of_lt hRt hG.2) R.right_prime

theorem insertRight_closed {Λ : ℕ → ℝ} {G : PrimeRegion} {S : List PrimeRegion}
    (hclosed : Closed Λ S) (hbefore : Before S G) :
    Closed Λ (insertRight Λ G S) := by
  classical
  cases S with
  | nil => simp [insertRight, Closed]
  | cons R tail =>
    have hRG := hbefore R (by simp)
    have hpair := List.pairwise_cons.mp hclosed
    by_cases hmerge : (G.left : ℝ) + 1 - R.right ≤ Λ (R.left + 1)
    · simp only [insertRight, if_pos hmerge]
      apply List.pairwise_cons.mpr
      refine ⟨?_, hpair.2⟩
      intro Q hQ
      simpa only [Separated, hull_left hRG] using hpair.1 Q hQ
    · simp only [insertRight, if_neg hmerge]
      apply List.pairwise_cons.mpr
      refine ⟨?_, hclosed⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with hQ | hQ
      · subst Q
        exact ⟨hRG, lt_of_not_ge hmerge⟩
      · obtain ⟨hQR, hsep⟩ := hpair.1 Q hQ
        have hle : (R.left : ℝ) ≤ G.left := by
          exact_mod_cast (le_trans (Nat.le_of_lt R.ordered) hRG)
        exact ⟨hbefore Q (by simp [hQ]), by linarith⟩

theorem insertRight_kept_antitone {Λ : ℕ → ℝ} {n₀ : ℕ}
    {G : PrimeRegion} {S : List PrimeRegion} :
    listKept n₀ (insertRight Λ G S) ⊆ listKept n₀ S := by
  classical
  intro n hn
  refine ⟨hn.1, ?_⟩
  intro Q hQ hQn
  change Q ∈ S at hQ
  cases S with
  | nil => simp at hQ
  | cons R tail =>
    by_cases hmerge : (G.left : ℝ) + 1 - R.right ≤ Λ (R.left + 1)
    · rcases List.mem_cons.mp hQ with hQ | hQ
      · subst Q
        exact hn.2 (R.hull G) (by simp [insertRight, hmerge])
          (contains_hull_left hQn)
      · exact hn.2 Q (by simp [insertRight, hmerge, hQ]) hQn
    · exact hn.2 Q (by
        change Q ∈ insertRight Λ G (R :: tail)
        simpa only [insertRight, if_neg hmerge] using List.mem_cons_of_mem G hQ) hQn

theorem insertRight_deletes_gap {Λ : ℕ → ℝ} {n₀ : ℕ}
    {G : PrimeRegion} {S : List PrimeRegion} {n : ℕ} (hn : G.Contains n) :
    n ∉ listKept n₀ (insertRight Λ G S) := by
  classical
  intro hk
  cases S with
  | nil => exact hk.2 G (by simp [insertRight]) hn
  | cons R tail =>
    by_cases hmerge : (G.left : ℝ) + 1 - R.right ≤ Λ (R.left + 1)
    · exact hk.2 (R.hull G) (by simp [insertRight, hmerge]) (contains_hull_right hn)
    · exact hk.2 G (by simp [insertRight, hmerge]) hn

/-- All new region starts come either from the old family or the inserted gap. -/
theorem insertRight_starts {Λ : ℕ → ℝ} {G : PrimeRegion} {S : List PrimeRegion}
    {t : ℕ} (hstarted : ∀ R ∈ S, R.left < t) (hG : G.left < t) :
    ∀ R ∈ insertRight Λ G S, R.left < t := by
  classical
  cases S with
  | nil => simpa [insertRight] using hG
  | cons Q tail =>
    by_cases hm : (G.left : ℝ) + 1 - Q.right ≤ Λ (Q.left + 1)
    · simp only [insertRight, if_pos hm, List.mem_cons, forall_eq_or_imp]
      exact ⟨lt_of_le_of_lt (min_le_right _ _) hG,
        fun R hR => hstarted R (by simp [hR])⟩
    · simp only [insertRight, if_neg hm, List.mem_cons, forall_eq_or_imp]
      exact ⟨hG, hstarted Q (by simp), fun R hR => hstarted R (by simp [hR])⟩

/-- A new deletion outside the primary gap is in the single selected connector. -/
theorem insertRight_new_deletion {Λ : ℕ → ℝ} {n₀ : ℕ}
    {G : PrimeRegion} {S : List PrimeRegion} (hbefore : Before S G)
    {n : ℕ} (hkept : n ∈ listKept n₀ S)
    (hdeleted : n ∉ listKept n₀ (insertRight Λ G S)) :
    G.Contains n ∨ ∃ R tail, S = R :: tail ∧
      (G.left : ℝ) + 1 - R.right ≤ Λ (R.left + 1) ∧ R.right ≤ n ∧ n ≤ G.left := by
  classical
  have hex : ∃ R ∈ insertRight Λ G S, R.Contains n := by
    by_contra h
    apply hdeleted
    refine ⟨hkept.1, ?_⟩
    push_neg at h
    exact h
  obtain ⟨Q, hQ, hnQ⟩ := hex
  cases S with
  | nil =>
    have : Q = G := by simpa [insertRight] using hQ
    exact Or.inl (this ▸ hnQ)
  | cons R tail =>
    by_cases hm : (G.left : ℝ) + 1 - R.right ≤ Λ (R.left + 1)
    · have hRG := hbefore R (by simp)
      simp only [insertRight, if_pos hm, List.mem_cons] at hQ
      rcases hQ with hQ | hQ
      · subst Q
        by_cases hnG : G.Contains n
        · exact Or.inl hnG
        · right
          refine ⟨R, tail, rfl, hm, ?_, ?_⟩
          all_goals
            have hnR := hkept.2 R (by simp)
            change ¬ (R.left < n ∧ n < R.right) at hnR
            change ¬ (G.left < n ∧ n < G.right) at hnG
            have hl := hnQ.1
            have hr := hnQ.2
            rw [hull_left hRG] at hl
            rw [hull_right hRG] at hr
            omega
      · exact False.elim (hkept.2 Q (by simp [hQ]) hnQ)
    · simp only [insertRight, if_neg hm, List.mem_cons] at hQ
      rcases hQ with hQ | hQ
      · exact Or.inl (hQ ▸ hnQ)
      · exact False.elim (hkept.2 Q (by simpa using hQ) hnQ)

theorem ordered_region_endpoints {S : List PrimeRegion}
    (hordered : S.Pairwise (fun Q R => R.right ≤ Q.left)) :
    ∀ R ∈ S, ∀ Q ∈ S, ¬ Q.Contains R.left ∧ ¬ Q.Contains R.right := by
  induction S with
  | nil => simp
  | cons P tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hordered
    have ih := ih htail
    intro R hR Q hQ
    rcases List.mem_cons.mp hR with hR | hR
    · subst R
      rcases List.mem_cons.mp hQ with hQ | hQ
      · subst Q
        simp [PrimeRegion.Contains]
      · have hle := hhead Q hQ
        have hp := P.ordered
        constructor <;> intro h <;> have := h.2 <;> omega
    · rcases List.mem_cons.mp hQ with hQ | hQ
      · subst Q
        have hle := hhead R hR
        have hr := R.ordered
        constructor <;> intro h <;> have := h.1 <;> omega
      · exact ih R hR Q hQ

theorem closed_endpoints_kept {Λ : ℕ → ℝ} {n₀ : ℕ} {S : List PrimeRegion}
    (hclosed : Closed Λ S) (hstart : ∀ R ∈ S, n₀ ≤ R.left) :
    EndpointsKept n₀ {R | R ∈ S} := by
  have hordered := hclosed.imp (fun h => h.1)
  intro R hR
  have hbase := hstart R hR
  refine ⟨⟨hbase, ?_⟩, ⟨le_trans hbase (Nat.le_of_lt R.ordered), ?_⟩⟩
  · intro Q hQ
    exact (ordered_region_endpoints hordered R hR Q hQ).1
  · intro Q hQ
    exact (ordered_region_endpoints hordered R hR Q hQ).2

theorem insertRight_above_cutoff {Λ : ℕ → ℝ} {G : PrimeRegion}
    {S : List PrimeRegion} {n₀ : ℕ} (hstart : ∀ R ∈ S, n₀ ≤ R.left)
    (hG : n₀ ≤ G.left) : ∀ R ∈ insertRight Λ G S, n₀ ≤ R.left := by
  classical
  cases S with
  | nil => simpa [insertRight] using hG
  | cons Q tail =>
    by_cases hm : (G.left : ℝ) + 1 - Q.right ≤ Λ (Q.left + 1)
    · simp only [insertRight, if_pos hm, List.mem_cons, forall_eq_or_imp]
      exact ⟨le_min (hstart Q (by simp)) hG, fun R hR => hstart R (by simp [hR])⟩
    · simp only [insertRight, if_neg hm, List.mem_cons, forall_eq_or_imp]
      exact ⟨hG, hstart Q (by simp), fun R hR => hstart R (by simp [hR])⟩

/-- Quantitative locality: only the primary interval and its short left connector
can create new deletions. This also covers a long gap by taking δ = 0 at its start. -/
theorem insertRight_locality {Λ : ℕ → ℝ} (hΛ : Monotone Λ)
    {n₀ t n : ℕ} {δ : ℝ} {G : PrimeRegion} {S : List PrimeRegion}
    (hbefore : Before S G) (ht : G.Contains t)
    (hbase : (t : ℝ) - δ ≤ (G.left : ℝ) + 1)
    (hΛpos : 0 ≤ Λ t) (hkept : n ∈ listKept n₀ S)
    (hdeleted : n ∉ listKept n₀ (insertRight Λ G S)) :
    (t : ℝ) - δ - Λ t ≤ n ∧ n < G.right := by
  rcases insertRight_new_deletion hbefore hkept hdeleted with hn | ⟨R, tail, heq, hm, hrn, hnl⟩
  · have hln : (G.left : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    exact ⟨by linarith, hn.2⟩
  · have hRG := hbefore R (by simp [heq])
    have hRt : R.left + 1 ≤ t := by have := R.ordered; have := ht.1; omega
    have hle := hΛ hRt
    have hrn' : (R.right : ℝ) ≤ n := by exact_mod_cast hrn
    exact ⟨by linarith, lt_of_le_of_lt hnl G.ordered⟩

end Erdos421
