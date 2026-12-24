module

public import Erdos421.CertificateShapes
public import Erdos421.CurveCounts
public import Erdos421.SmallBlockCounts


@[expose] public section

namespace Erdos421
open Finset Filter
open scoped Classical

/-- Finite families covering all short certificate upper intervals. The large
permanent-region family includes both one-factor and longer upper intervals. -/
noncomputable def certificateCandidates (P : SweepParameters) (N X L K T : ℕ) : Finset (ℕ × ℕ) :=
  smallBlockIntervalCandidates (sweepFinal P) X N ∪
  (ordinaryUnitValues N).image (fun d => (d, 1)) ∪
  (smallPinnedUnitCandidates N T K).image (fun d => (d, 1)) ∪
  ordinaryCurveCandidates N L ∪ pinnedCurveCandidates N K T ∪
  pinnedIntervalCandidates (largePermanentRegions P N T) N K

theorem ordinary_certificate_candidates {B : Finset ℕ} {c d N L : ℕ}
    (hinterval : OrdinaryInterval B) (hpos : ∀ n ∈ B, 2 ≤ n ∧ n < c)
    (hcd : c ≤ d) (hdN : d ≤ N) (hlen : B.card ≤ L)
    (heq : product B = product (Icc c d)) :
    (c, d + 1 - c) ∈ (ordinaryUnitValues N).image (fun d => (d, 1)) ∪ ordinaryCurveCandidates N L := by
  classical
  obtain ⟨a, b, hab, hB⟩ := hinterval
  have haB : a ∈ B := by rw [hB]; exact mem_Icc.mpr ⟨le_refl _, hab⟩
  have hbB : b ∈ B := by rw [hB]; exact mem_Icc.mpr ⟨hab, le_refl _⟩
  have ha := (hpos a haB).1
  have hb := (hpos b hbB).2
  have hc : 1 ≤ c := by have := (hpos a haB).2; omega
  have hsurp := surplus_sign (show B.Nonempty from ⟨a, haB⟩) (nonempty_Icc.mpr hcd)
    (fun n hn m hm => (hpos n hn).2.trans_le (mem_Icc.mp hm).1) heq
  simp only [Nat.card_Icc] at hsurp
  by_cases hm : d + 1 - c = 1
  · have hdc : d = c := by omega
    have hp : product B = c := by simpa only [hdc, Icc_self, product, prod_singleton] using heq
    have hmem := ordinary_unit_certificate_mem ⟨a, b, hab, hB⟩
      (fun n hn => (hpos n hn).1) (fun n hn => (hpos n hn).2) hp (hcd.trans hdN)
    apply mem_union_left
    rw [hm]
    exact mem_image.mpr ⟨c, hmem, rfl⟩
  · apply mem_union_right
    have hk : B.card = b + 1 - a := by rw [hB, Nat.card_Icc]
    have hx : b - B.card + 1 = a := by omega
    have hrep : B = Icc (b - B.card + 1) b := by rw [hx]; exact hB
    exact ordinary_curve_certificate_mem (by omega : B.card ≤ b) hc hcd (by omega) hdN
      (by omega) hsurp hlen (hrep ▸ heq)

theorem ordinary_certificate_mem_cover (P : SweepParameters) {B : Finset ℕ} {c d N X L K T : ℕ}
    (hinterval : OrdinaryInterval B) (hpos : ∀ n ∈ B, 2 ≤ n ∧ n < c)
    (hcd : c ≤ d) (hdN : d ≤ N) (hlen : B.card ≤ L)
    (heq : product B = product (Icc c d)) :
    (c, d + 1 - c) ∈ certificateCandidates P N X L K T := by
  have h := ordinary_certificate_candidates hinterval hpos hcd hdN hlen heq
  simp only [certificateCandidates, mem_union] at *
  tauto

attribute [-instance] Finset.decidableExistsAndFinset in
theorem pinned_certificate_mem_cover (P : SweepParameters) {B : Finset ℕ} {R : PrimeRegion}
    {k₁ k₂ c d N X L K T : ℕ} (hperm : PermanentRegion P R)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hkleft : k₁ ≤ R.left) (hlen : k₁ + k₂ ≤ K)
    (hpos : ∀ n ∈ B, 2 ≤ n ∧ n < c) (hcd : c ≤ d) (hdN : d ≤ N)
    (hmk : d + 1 - c < k₁ + k₂)
    (hpin : B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1))
    (heq : product B = product (Icc c d)) :
    (c, d + 1 - c) ∈ certificateCandidates P N X L K T := by
  classical
  have hlB : R.left ∈ B := by
    rw [hpin]
    exact mem_union_left _ (mem_Icc.mpr ⟨by omega, le_refl _⟩)
  have hrB : R.right ∈ B := by
    rw [hpin]
    exact mem_union_right _ (mem_Icc.mpr ⟨le_refl _, by omega⟩)
  have hc : 1 ≤ c := by have := hpos _ hlB; omega
  have hleftN : R.left ≤ N := by have := (hpos _ hlB).2; omega
  have hrightN : R.right ≤ N := by have := (hpos _ hrB).2; omega
  have hk₁K : k₁ ≤ K := by omega
  have hk₂K : k₂ ≤ K := by omega
  by_cases hsize : R.right - R.left - 1 ≤ T
  · by_cases hm : d + 1 - c = 1
    · have hdc : d = c := by omega
      have hp : product B = c := by simpa only [hdc, Icc_self, product, prod_singleton] using heq
      have hmem := small_pinned_unit_mem (fun n hn => (hpos n hn).1.trans' (by norm_num))
        hlB hrB hk₁ hk₂ hk₁K hk₂K hsize hpin hp (hcd.trans hdN)
      have hu : (c, d + 1 - c) ∈ (smallPinnedUnitCandidates N T K).image (fun d => (d, 1)) := by
        rw [hm]
        exact mem_image.mpr ⟨c, hmem, rfl⟩
      simp only [certificateCandidates, mem_union]
      tauto
    · have hu := pinned_curve_certificate_mem hkleft hk₁ hk₂ hk₁K hk₂K hsize hleftN hc hcd hdN
        (by omega) hmk hpin heq
      simp only [certificateCandidates, mem_union]
      tauto
  · have hR : R ∈ largePermanentRegions P N T := by
      exact mem_filter.mpr ⟨(mem_boundedPrimeRegions N R).mpr hrightN, hperm, by omega⟩
    have hu : (c, d + 1 - c) ∈ pinnedIntervalCandidates (largePermanentRegions P N T) N K := by
      have hupp : c + (d + 1 - c) - 1 = d := by omega
      unfold pinnedIntervalCandidates
      apply (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hc, hcd.trans hdN⟩,
        mem_Icc.mpr ⟨by omega, by omega⟩⟩, (R, (k₁, k₂)), ?_, ?_⟩
      · exact mem_product.mpr ⟨hR, mem_product.mpr ⟨mem_Icc.mpr ⟨hk₁, hk₁K⟩,
          mem_Icc.mpr ⟨hk₂, hk₂K⟩⟩⟩
      · simpa only [hupp, ← hpin] using heq.symm
    simp only [certificateCandidates, mem_union]
    tauto

/-- All actual short certificates enter the six-family cover, uniformly in the
initial cutoff. Localization uses Jia and the buffered induction seed explicitly. -/
theorem eventually_short_certificate_cover (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ u : ℕ, ∀ G : PrimeGap,
      ∀ X L K T : ℕ,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      n₀ + u ≤ N → G.Contains (n₀ + u) → G.width < ellReal G.left →
      X = ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ → L = ⌊ellReal N⌋₊ →
      K = ⌊19 * logScale N⌋₊ →
      SweepCertificate (manuscriptParameters n₀) (sweepStates (manuscriptParameters n₀) u) (n₀ + u) G →
      ∃ c : ℕ, c ≤ n₀ + u ∧ (c, n₀ + u + 1 - c) ∈
        certificateCandidates (manuscriptParameters n₀) N X L K T := by
  filter_upwards [eventually_typeTwo_certificate_one_region M hM hJ,
    eventually_logScale_small] with N hreduce hsmall
  intro n₀ u G X L K T hP hseed hdN hdG hshort hX hL hK hcert
  obtain ⟨B, c, hcd, hcG, hpos, heq, htypes⟩ := hcert
  refine ⟨c, hcd, ?_⟩
  have hcardFloor {v : ℕ} (hv : (v : ℝ) ≤ ellReal N) : v ≤ L := by
    rw [hL]
    exact Nat.le_floor hv
  rcases htypes with htype | htype
  · obtain ⟨hinterval, H, hHshort, hinside⟩ := htype
    have hlen : (B.card : ℝ) ≤ ellReal N :=
      (block_card_lt_gap_width hinside).le.trans (hHshort.le.trans (ellReal_nat_mono hdN))
    exact ordinary_certificate_mem_cover (manuscriptParameters n₀) hinterval hpos hcd hdN
      (hcardFloor hlen) heq
  · have hB := typeTwo_is_final_block (manuscriptParameters n₀) hP htype
    have hmaxN : B.max' hB.1 ≤ N := by have := (hpos _ (B.max'_mem hB.1)).2; omega
    have hc : 2 ≤ c := by
      obtain ⟨b, hb⟩ := hB.1
      have := hpos b hb
      omega
    by_cases hsmallB : (B.max' hB.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ)
    · have hbx : ∀ n ∈ B, n ≤ X := by
        intro n hn
        rw [hX]
        exact Nat.le_floor ((Nat.cast_le.mpr (B.le_max' _ hn)).trans hsmallB)
      have hu := small_block_certificate_mem hB hc hcd hdN
        (fun n hn => (show 1 ≤ 2 by norm_num).trans (hpos n hn).1) hbx
        (fun n hn => (B.le_max' _ hn).trans hmaxN) heq
      simp only [certificateCandidates, mem_union]
      tauto
    · by_cases hprime : ∃ p ∈ B, p.Prime
      · obtain ⟨S, hS, hScard, hlen⟩ := hreduce n₀ u B c G htype hP hseed hdN hcd hcG hdG
          hshort hpos heq hprime (lt_of_not_ge hsmallB)
        have hlenK : B.card ≤ K := by rw [hK]; exact Nat.le_floor hlen
        have hlenL : B.card ≤ L := hcardFloor (hlen.trans (by have := logScale_nonneg (N : ℝ); linarith))
        rcases block_shapes_of_one_region (manuscriptParameters n₀) hP hB hS hScard with
          hinterval | ⟨R, k₁, k₂, hperm, _, hk₁, hk₂, hkleft, hklen, hpin⟩
        · exact ordinary_certificate_mem_cover (manuscriptParameters n₀)
            ⟨B.min' hB.1, B.max' hB.1, B.min'_le _ (B.max'_mem hB.1), hinterval⟩
            hpos hcd hdN hlenL heq
        · have hsurp := surplus_sign hB.1 (nonempty_Icc.mpr hcd)
            (fun n hn m hm => (hpos n hn).2.trans_le (mem_Icc.mp hm).1) heq
          simp only [Nat.card_Icc, hklen] at hsurp
          exact pinned_certificate_mem_cover (manuscriptParameters n₀) hperm hk₁ hk₂ hkleft
            (hklen ▸ hlenK) hpos hcd hdN hsurp hpin heq
      · have hfree : ∀ p ∈ B, ¬ p.Prime := by simpa only [not_exists, not_and] using hprime
        obtain ⟨hinterval, _⟩ := final_prime_free_block (manuscriptParameters n₀) hP hB hfree
        have hlen := final_prime_free_block_short (manuscriptParameters n₀) hP hB hfree
        exact ordinary_certificate_mem_cover (manuscriptParameters n₀)
          ⟨B.min' hB.1, B.max' hB.1, B.min'_le _ (B.max'_mem hB.1), hinterval⟩
          hpos hcd hdN (hcardFloor (hlen.le.trans (ellReal_nat_mono hmaxN))) heq

end Erdos421
