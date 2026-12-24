module

public import Erdos421.UniformLocalization
public import Erdos421.BlockSurplus


@[expose] public section

namespace Erdos421
open Finset Filter Topology

/-- The last-prime argument only needs the lower block to be final. The upper
interval may be a currently intact interval about to be deleted. -/
theorem certificate_prime_crossing_separation (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d : ℕ}
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d))
    (hprime : ∃ p ∈ B, p.Prime) :
    (2 : ℝ) * B.max' hB.1 - 2 * P.gapScale (B.max' hB.1) < d := by
  classical
  let x := B.max' hB.1
  let primes := B.filter Nat.Prime
  have hnonempty : primes.Nonempty := by
    obtain ⟨p, hpB, hp⟩ := hprime
    exact ⟨p, mem_filter.mpr ⟨hpB, hp⟩⟩
  let p := primes.max' hnonempty
  have hpmem := mem_filter.mp (primes.max'_mem hnonempty)
  have hpB : p ∈ B := hpmem.1
  have hp : p.Prime := hpmem.2
  have hmax : ∀ q ∈ B, q.Prime → q ≤ p := fun q hq hqp =>
    primes.le_max' q (mem_filter.mpr ⟨hq, hqp⟩)
  have hpx : p ≤ x := B.le_max' p hpB
  have hcross := prime_crossing (d := d) hp hpB hbelow
    (fun n hn => (mem_Icc.mp hn).2) heq
  have hcross' : (2 : ℝ) * p ≤ d := by exact_mod_cast hcross
  have hxstart := final_kept_above_start P (hB.2.1 x (B.max'_mem hB.1))
  change (2 : ℝ) * x - 2 * P.gapScale x < d
  by_cases hequal : p = x
  · have hpos := hP.gap_pos x hxstart
    rw [hequal] at hcross'
    linarith
  · obtain ⟨G, hpG, hGp, hxG⟩ := prime_free_interval_in_gap hp (Nat.le_succ p)
      (show p + 1 ≤ x by omega) (fun n hpn hnx =>
        (tail_after_last_prime P hP hB hpB hmax (by omega) hnx).2)
    have hleft : G.left = p := by omega
    have hxinside : G.Contains x := ⟨by omega, hxG⟩
    have hstart : P.start ≤ G.left := (final_kept_above_start P (hB.2.1 p hpB)).trans hpG
    have hintact := gap_intact_final_of_kept P hstart hxinside (hB.2.1 x (B.max'_mem hB.1))
    have hshort := final_intact_gap_short P hP.start_three hstart hintact
    have hscale := hP.gap_mono (Nat.le_of_lt hxinside.1)
    have hxr : (x : ℝ) < G.right := by exact_mod_cast hxG
    dsimp only [PrimeGap.width] at hshort
    rw [hleft] at hshort hscale
    linarith

theorem certificate_prime_crossing_strong (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d : ℕ} (hcd : c ≤ d)
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d))
    (hprime : ∃ p ∈ B, p.Prime) (hshort : ((d + 1 - c : ℕ) : ℝ) ≤ P.gapScale d) :
    (199 / 100 : ℝ) * B.max' hB.1 < c := by
  have hxstart := final_kept_above_start P (hB.2.1 _ (B.max'_mem hB.1))
  have hxd := hbelow _ (B.max'_mem hB.1) d (mem_Icc.mpr ⟨hcd, le_refl _⟩)
  have hdstart : P.start ≤ d := hxstart.trans hxd.le
  have hsep := certificate_prime_crossing_separation P hP hB hbelow heq hprime
  have hcard : d + 1 - c + c = d + 1 := by omega
  have hcard' : ((d + 1 - c : ℕ) : ℝ) + c = (d : ℝ) + 1 := by exact_mod_cast hcard
  have hsmallx := hP.gap_small _ hxstart
  have hsmalld := hP.gap_small d hdstart
  have hxnonneg : (0 : ℝ) ≤ B.max' hB.1 := Nat.cast_nonneg _
  linarith

theorem certificate_max_half_bound (n₀ : ℕ) (hP : LocalScales (manuscriptParameters n₀))
    {B : Finset ℕ} (hB : IsBlock (sweepFinal (manuscriptParameters n₀)) B)
    {c d N : ℕ} (hcd : c ≤ d) (hdN : d ≤ N)
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d))
    (hprime : ∃ p ∈ B, p.Prime) :
    B.max' hB.1 ≤ N ∧ (B.max' hB.1 : ℝ) ≤ (N : ℝ) / 2 + ellReal N := by
  have hxN := (hbelow _ (B.max'_mem hB.1) d (mem_Icc.mpr ⟨hcd, le_refl _⟩)).le.trans hdN
  have hsep := certificate_prime_crossing_separation (manuscriptParameters n₀) hP hB hbelow heq hprime
  change (2 : ℝ) * B.max' hB.1 - 2 * ellReal (B.max' hB.1) < d at hsep
  have hmono := ellReal_nat_mono hxN
  have hdN' : (d : ℝ) ≤ N := Nat.cast_le.mpr hdN
  exact ⟨hxN, by linarith⟩

/-- The paper's localization conclusion for actual type II certificates in
short selected gaps, uniformly in the initial prime cutoff. -/
theorem eventually_typeTwo_certificate_localized (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ u : ℕ, ∀ B : Finset ℕ, ∀ c : ℕ, ∀ G : PrimeGap,
      ∀ htype : CertificateTypeTwo (manuscriptParameters n₀)
        (sweepStates (manuscriptParameters n₀) u) (n₀ + u) B,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      n₀ + u ≤ N → c ≤ n₀ + u → G.Contains c → G.Contains (n₀ + u) →
      G.width < ellReal G.left → (∀ n ∈ B, 2 ≤ n ∧ n < c) →
      product B = product (Icc c (n₀ + u)) → (∃ p ∈ B, p.Prime) →
      (N : ℝ) ^ (1 / 5 : ℝ) < B.max' htype.1.1 →
      (B.max' htype.1.1 : ℝ) / 2 < B.min' htype.1.1 := by
  filter_upwards [eventually_localization_under_seed M hM hJ] with N hN
  intro n₀ u B c G htype hP hseed hdN hcd hcG hdG hshort hpos heq hprime hNx
  have hB := typeTwo_is_final_block (manuscriptParameters n₀) hP htype
  have hbelow : Below B (Icc c (n₀ + u)) := by
    intro n hn m hm
    exact (hpos n hn).2.trans_le (mem_Icc.mp hm).1
  have hhalf := certificate_max_half_bound n₀ hP hB hcd hdN hbelow heq hprime
  have hinside : ∀ n ∈ Icc c (n₀ + u), G.Contains n := by
    intro n hn
    obtain ⟨hcn, hnd⟩ := mem_Icc.mp hn
    exact ⟨hcG.1.trans_le hcn, hnd.trans_lt hdG.2⟩
  have hlen := block_card_lt_gap_width hinside
  simp only [Nat.card_Icc] at hlen
  have hscale := ellReal_nat_mono (hdG.1.le.trans hdN)
  exact hN n₀ B hB c (n₀ + u) hP hseed hhalf.1 hdN hNx hhalf.2
    (hlen.le.trans (hshort.le.trans hscale)) heq

end Erdos421
