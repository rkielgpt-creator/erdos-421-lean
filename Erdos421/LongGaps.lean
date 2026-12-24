module

public import Erdos421.Regions
public import Erdos421.AnalyticObligations
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod


@[expose] public section

namespace Erdos421
open Finset

theorem exceptional_of_gap_margin {θ : ℝ} {G : PrimeGap} {n : ℕ}
    (hleft : G.left < n) (hmargin : (n : ℝ) + (n : ℝ) ^ θ < G.right) :
    Exceptional θ n := by
  rintro ⟨p, hp, hnp, hbound⟩
  apply G.no_prime p (hleft.trans hnp) _ hp
  exact_mod_cast (hbound.trans_lt hmargin)

theorem contains_of_gap_margin {θ : ℝ} {G : PrimeGap} {n : ℕ}
    (hleft : G.left < n) (hmargin : (n : ℝ) + (n : ℝ) ^ θ < G.right) :
    G.Contains n := by
  refine ⟨hleft, ?_⟩
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg n) θ
  have : (n : ℝ) < G.right := by linarith
  exact_mod_cast this

/-- Disjoint ordinary gaps supply disjoint prefixes of exceptional integers. -/
theorem gap_count_from_exceptional_prefixes {θ : ℝ} (S : Finset PrimeGap) (K M : ℕ)
    (hbound : ∀ G ∈ S, G.left + K ≤ M)
    (hmargin : ∀ G ∈ S, ∀ r : ℕ, 1 ≤ r → r ≤ K →
      ((G.left + r : ℕ) : ℝ) + ((G.left + r : ℕ) : ℝ) ^ θ < G.right) :
    S.card * K ≤ exceptionalCount θ M := by
  classical
  let f : PrimeGap × ℕ → ℕ := fun z => z.1.left + z.2
  have hcard : (S.product (Icc 1 K)).card ≤ (exceptionalNumbers θ M).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hG, hr⟩ := mem_product.mp hz
      obtain ⟨hr1, hrK⟩ := mem_Icc.mp hr
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, ?_⟩, ?_⟩
      · have := hbound z.1 hG
        dsimp only [f]
        omega
      · exact exceptional_of_gap_margin (by dsimp [f]; omega)
          (hmargin z.1 hG z.2 hr1 hrK)
    · intro z hz w hw heq
      obtain ⟨hzG, hzR⟩ := mem_product.mp hz
      obtain ⟨hwG, hwR⟩ := mem_product.mp hw
      obtain ⟨hz1, hzK⟩ := mem_Icc.mp hzR
      obtain ⟨hw1, hwK⟩ := mem_Icc.mp hwR
      have hzinside : z.1.Contains (f z) := contains_of_gap_margin
        (by dsimp [f]; omega) (hmargin z.1 hzG z.2 hz1 hzK)
      have hwinside : w.1.Contains (f w) := contains_of_gap_margin
        (by dsimp [f]; omega) (hmargin w.1 hwG w.2 hw1 hwK)
      rw [← heq] at hwinside
      have hG := PrimeGap.eq_of_common_point hzinside hwinside
      have hr : z.2 = w.2 := by dsimp only [f] at heq; rw [hG] at heq; omega
      exact Prod.ext hG hr
  have hprod : (S.product (Icc 1 K)).card = S.card * (Icc 1 K).card :=
    Finset.card_product S (Icc 1 K)
  rw [hprod] at hcard
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, exceptionalCount] using hcard

noncomputable def gapMassNumbers (S : Finset PrimeGap) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun n => ∃ G ∈ S, G.Contains n)

noncomputable def gapMass (S : Finset PrimeGap) (N : ℕ) : ℕ := (gapMassNumbers S N).card

/-- Every nonexceptional integer in a gap lies within one short-interval length
of that gap's right endpoint. -/
theorem gap_point_near_right {θ : ℝ} (hθ : 0 ≤ θ) {G : PrimeGap} {n N K : ℕ}
    (hn : G.Contains n) (hnN : n ≤ N) (hK : (N : ℝ) ^ θ ≤ K)
    (hgood : ¬ Exceptional θ n) : G.right ≤ n + K := by
  classical
  obtain ⟨p, hp, hnp, hbound⟩ := Classical.not_not.mp hgood
  have hrp : G.right ≤ p := by
    by_contra h
    exact G.no_prime p (hn.1.trans hnp) (by omega) hp
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hnN) hθ
  have hrp' : (G.right : ℝ) ≤ p := Nat.cast_le.mpr hrp
  have : (G.right : ℝ) ≤ (n : ℝ) + K := by linarith
  exact_mod_cast this

/-- An exact finite form of the long-gap mass argument; it applies to any finite
family of gaps, with no asymptotic or prime-distribution assumption. -/
theorem gap_mass_le_exceptional_add_tails {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Finset PrimeGap) (N K : ℕ) (hK : (N : ℝ) ^ θ ≤ K) :
    gapMass S N ≤ exceptionalCount θ N + S.card * K := by
  classical
  let tails := S.biUnion (fun G => Ico (G.right - K) G.right)
  have hcover : gapMassNumbers S N ⊆ exceptionalNumbers θ N ∪ tails := by
    intro n hn
    obtain ⟨hnI, G, hG, hnG⟩ := mem_filter.mp hn
    by_cases he : Exceptional θ n
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hnI, he⟩))
    · apply mem_union.mpr
      right
      apply mem_biUnion.mpr
      refine ⟨G, hG, mem_Ico.mpr ⟨?_, hnG.2⟩⟩
      have := gap_point_near_right hθ hnG (mem_Icc.mp hnI).2 hK he
      omega
  have htails : tails.card ≤ S.card * K := by
    calc
      tails.card ≤ ∑ G ∈ S, (Ico (G.right - K) G.right).card := card_biUnion_le
      _ ≤ ∑ _G ∈ S, K := sum_le_sum (fun G _ => by rw [Nat.card_Ico]; omega)
      _ = S.card * K := by simp
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left htails _))

theorem gap_mass_le_exceptional_add_ceiling {θ : ℝ} (hθ : 0 ≤ θ)
    (S : Finset PrimeGap) (N : ℕ) :
    gapMass S N ≤ exceptionalCount θ N + S.card * ⌈(N : ℝ) ^ θ⌉₊ :=
  gap_mass_le_exceptional_add_tails hθ S N _ (Nat.le_ceil _)

end Erdos421
