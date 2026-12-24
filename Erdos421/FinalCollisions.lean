module

public import Erdos421.Sweep


@[expose] public section

namespace Erdos421
open Finset

theorem final_kept_above_start (P : SweepParameters) {n : ℕ} (hn : n ∈ sweepFinal P) :
    P.start ≤ n := (hn 0).1

theorem final_prime_free_block (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) (hfree : ∀ p ∈ B, ¬ p.Prime) :
    B = Icc (B.min' hB.1) (B.max' hB.1) ∧
    ∃ G : PrimeGap, P.start ≤ G.left ∧ G.Intact (sweepFinal P) ∧
      G.width < P.gapScale G.left ∧ ∀ n ∈ B, G.Contains n := by
  obtain ⟨u, hcurrent⟩ := final_block_eventually_current P hP hB
  have hends := sweepStates_endpoints_kept P u
  refine ⟨prime_free_block_eq_Icc hends hcurrent hfree, ?_⟩
  obtain ⟨G, hstart, _, hinside⟩ := prime_free_block_in_intact_gap
    hP.start_prime hends hcurrent hfree
  obtain ⟨n, hn⟩ := hB.1
  have hintact := gap_intact_final_of_kept P hstart (hinside n hn) (hB.2.1 n hn)
  exact ⟨G, hstart, hintact, final_intact_gap_short P hP.start_three hstart hintact, hinside⟩

theorem block_card_lt_gap_width {B : Finset ℕ} {G : PrimeGap}
    (hinside : ∀ n ∈ B, G.Contains n) : (B.card : ℝ) < G.width := by
  have hsubset : B ⊆ Ioo G.left G.right := fun n hn => mem_Ioo.mpr (hinside n hn)
  have hcard := Finset.card_le_card hsubset
  rw [Nat.card_Ioo] at hcard
  have hnat : B.card + G.left < G.right := by have := G.ordered; omega
  have hreal : (B.card : ℝ) + G.left < G.right := by exact_mod_cast hnat
  dsimp only [PrimeGap.width]
  linarith

theorem final_prime_free_block_short (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) (hfree : ∀ p ∈ B, ¬ p.Prime) :
    (B.card : ℝ) < P.gapScale (B.max' hB.1) := by
  obtain ⟨_, G, _, _, hshort, hinside⟩ := final_prime_free_block P hP hB hfree
  have hle := hP.gap_mono (Nat.le_of_lt (hinside _ (B.max'_mem hB.1)).1)
  exact (block_card_lt_gap_width hinside).trans_le (hshort.le.trans hle)

theorem final_upper_block (P : SweepParameters) (hP : LocalScales P)
    {B₁ B₂ : Finset ℕ} (hB₁ : IsBlock (sweepFinal P) B₁)
    (hB₂ : IsBlock (sweepFinal P) B₂) (hbelow : Below B₁ B₂)
    (heq : product B₁ = product B₂) :
    B₂ = Icc (B₂.min' hB₂.1) (B₂.max' hB₂.1) ∧
    ∃ G : PrimeGap, P.start ≤ G.left ∧ G.Intact (sweepFinal P) ∧
      G.width < P.gapScale G.left ∧ ∀ n ∈ B₂, G.Contains n := by
  apply final_prime_free_block P hP hB₂
  apply upper_has_no_prime _ hbelow heq
  intro n hn
  have := final_kept_above_start P (hB₁.2.1 n hn)
  have := hP.start_three
  omega

/-- After the last prime element of a final block, every integer through the
block maximum is kept and composite. A crossed region would supply a later prime. -/
theorem tail_after_last_prime (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {p : ℕ} (hpB : p ∈ B)
    (hmax : ∀ q ∈ B, q.Prime → q ≤ p) {n : ℕ}
    (hpn : p < n) (hnx : n ≤ B.max' hB.1) : n ∈ B ∧ ¬ n.Prime := by
  obtain ⟨u, hcurrent⟩ := final_block_eventually_current P hP hB
  have hends := sweepStates_endpoints_kept P u
  have hnkept : n ∈ sweepKept P u := by
    refine ⟨le_trans (hcurrent.2.1 p hpB).1 (Nat.le_of_lt hpn), ?_⟩
    intro R hR hnR
    have hrB := (region_endpoints_in_block hends hcurrent hpB (B.max'_mem hB.1)
      (Nat.le_of_lt hpn) hnx hR hnR).2
    have hle := hmax R.right hrB R.right_prime
    have := hnR.2
    omega
  have hnB := hcurrent.2.2 p hpB (B.max' hB.1) (B.max'_mem hB.1) n hnkept
    (Nat.le_of_lt hpn) hnx
  exact ⟨hnB, fun hnprime => (Nat.not_le_of_lt hpn) (hmax n hnB hnprime)⟩

theorem final_prime_crossing_separation (P : SweepParameters) (hP : LocalScales P)
    {B₁ B₂ : Finset ℕ} (hB₁ : IsBlock (sweepFinal P) B₁)
    (hB₂ : IsBlock (sweepFinal P) B₂) (hbelow : Below B₁ B₂)
    (heq : product B₁ = product B₂) (hprime : ∃ p ∈ B₁, p.Prime) :
    (2 : ℝ) * B₁.max' hB₁.1 - 2 * P.gapScale (B₁.max' hB₁.1) < B₂.max' hB₂.1 := by
  classical
  let x := B₁.max' hB₁.1
  let d := B₂.max' hB₂.1
  let primes := B₁.filter Nat.Prime
  have hnonempty : primes.Nonempty := by
    obtain ⟨p, hpB, hp⟩ := hprime
    exact ⟨p, mem_filter.mpr ⟨hpB, hp⟩⟩
  let p := primes.max' hnonempty
  have hpmem := mem_filter.mp (primes.max'_mem hnonempty)
  have hpB : p ∈ B₁ := hpmem.1
  have hp : p.Prime := hpmem.2
  have hmax : ∀ q ∈ B₁, q.Prime → q ≤ p := fun q hq hqp =>
    primes.le_max' q (mem_filter.mpr ⟨hq, hqp⟩)
  have hpx : p ≤ x := B₁.le_max' p hpB
  have hcross := prime_crossing (d := d) hp hpB hbelow (fun n hn => B₂.le_max' n hn) heq
  have hcross' : (2 : ℝ) * p ≤ d := by exact_mod_cast hcross
  have hxstart := final_kept_above_start P (hB₁.2.1 x (B₁.max'_mem hB₁.1))
  change (2 : ℝ) * x - 2 * P.gapScale x < d
  by_cases hequal : p = x
  · have hpos := hP.gap_pos x hxstart
    rw [hequal] at hcross'
    linarith
  · have hpx' : p < x := by omega
    obtain ⟨G, hpG, hGp, hxG⟩ := prime_free_interval_in_gap hp (Nat.le_succ p)
      (show p + 1 ≤ x by omega) (fun n hpn hnx =>
        (tail_after_last_prime P hP hB₁ hpB hmax (by omega) hnx).2)
    have hleft : G.left = p := by omega
    have hxinside : G.Contains x := ⟨by omega, hxG⟩
    have hstart : P.start ≤ G.left :=
      (final_kept_above_start P (hB₁.2.1 p hpB)).trans hpG
    have hintact := gap_intact_final_of_kept P hstart hxinside
      (hB₁.2.1 x (B₁.max'_mem hB₁.1))
    have hshort := final_intact_gap_short P hP.start_three hstart hintact
    have hscale := hP.gap_mono (Nat.le_of_lt hxinside.1)
    have hxr : (x : ℝ) < G.right := by exact_mod_cast hxG
    dsimp only [PrimeGap.width] at hshort
    rw [hleft] at hshort hscale
    linarith

theorem final_prime_crossing_strong (P : SweepParameters) (hP : LocalScales P)
    {B₁ B₂ : Finset ℕ} (hB₁ : IsBlock (sweepFinal P) B₁)
    (hB₂ : IsBlock (sweepFinal P) B₂) (hbelow : Below B₁ B₂)
    (heq : product B₁ = product B₂) (hprime : ∃ p ∈ B₁, p.Prime) :
    (199 / 100 : ℝ) * B₁.max' hB₁.1 < B₂.min' hB₂.1 := by
  let x := B₁.max' hB₁.1
  let c := B₂.min' hB₂.1
  let d := B₂.max' hB₂.1
  have hx := final_kept_above_start P (hB₁.2.1 x (B₁.max'_mem hB₁.1))
  have hd := final_kept_above_start P (hB₂.2.1 d (B₂.max'_mem hB₂.1))
  have hcd : c ≤ d := B₂.le_max' c (B₂.min'_mem hB₂.1)
  have hsep := final_prime_crossing_separation P hP hB₁ hB₂ hbelow heq hprime
  change (2 : ℝ) * x - 2 * P.gapScale x < d at hsep
  obtain ⟨hinterval, G, _, _, hshort, hinside⟩ := final_upper_block P hP hB₁ hB₂ hbelow heq
  have hlength : (B₂.card : ℝ) < P.gapScale d :=
    (block_card_lt_gap_width hinside).trans_le
      (hshort.le.trans (hP.gap_mono (Nat.le_of_lt (hinside d (B₂.max'_mem hB₂.1)).1)))
  have hcard : B₂.card + c = d + 1 := by
    rw [hinterval, Nat.card_Icc]
    dsimp only [c, d] at hcd ⊢
    omega
  have hcard' : (B₂.card : ℝ) + c = (d : ℝ) + 1 := by exact_mod_cast hcard
  have hsmallx := hP.gap_small x hx
  have hsmalld := hP.gap_small d hd
  have hxnonneg : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  change (199 / 100 : ℝ) * x < c
  linarith

/-- The sweep has no surviving collision between separated nonempty blocks.
This is the full collision-elimination argument for the actual recursive process;
it assumes only the explicitly listed elementary scale conditions, not a bound
on certificate counts or a density assertion. -/
theorem sweepFinal_no_block_collision (P : SweepParameters) (hP : LocalScales P)
    {B₁ B₂ : Finset ℕ} (hB₁ : IsBlock (sweepFinal P) B₁)
    (hB₂ : IsBlock (sweepFinal P) B₂) (hbelow : Below B₁ B₂) :
    product B₁ ≠ product B₂ := by
  classical
  intro heq
  let x := B₁.max' hB₁.1
  let c := B₂.min' hB₂.1
  let d := B₂.max' hB₂.1
  have hxB : x ∈ B₁ := B₁.max'_mem hB₁.1
  have hcB : c ∈ B₂ := B₂.min'_mem hB₂.1
  have hdB : d ∈ B₂ := B₂.max'_mem hB₂.1
  have hcd : c ≤ d := B₂.le_max' c hcB
  have hxd : x < d := hbelow x hxB d hdB
  have hdstart := final_kept_above_start P (hB₂.2.1 d hdB)
  let u := d - P.start
  have hstage : P.start + u = d := by omega
  obtain ⟨hinterval, G, hGstart, hGintact, _, hinside⟩ :=
    final_upper_block P hP hB₁ hB₂ hbelow heq
  have htype : CertificateTypeOne P d B₁ ∨ CertificateTypeTwo P (sweepStates P u) d B₁ := by
    by_cases hprime : ∃ p ∈ B₁, p.Prime
    · right
      have hstrong := final_prime_crossing_strong P hP hB₁ hB₂ hbelow heq hprime
      change (199 / 100 : ℝ) * x < c at hstrong
      have hxcut : (x : ℝ) < (d : ℝ) - P.window d := by
        have hW := hP.window_small d hdstart
        have hcd' : (c : ℝ) ≤ d := by exact_mod_cast hcd
        have hdpos : (0 : ℝ) < d := by
          have := hP.start_three
          exact_mod_cast (show 0 < d by omega)
        by_contra h
        have hge := le_of_not_gt h
        linarith
      have hbound : ∀ n ∈ B₁, (n : ℝ) < (d : ℝ) - P.window d := fun n hn =>
        (Nat.cast_le.mpr (B₁.le_max' n hn)).trans_lt hxcut
      refine ⟨final_block_current P hP hB₁ ?_, hbound⟩
      simpa only [hstage] using hbound
    · left
      have hfree : ∀ p ∈ B₁, ¬ p.Prime := fun p hp hprimep => hprime ⟨p, hp, hprimep⟩
      obtain ⟨hordinary, H, _, _, hHshort, hHinside⟩ := final_prime_free_block P hP hB₁ hfree
      refine ⟨⟨B₁.min' hB₁.1, x, B₁.min'_le x hxB, hordinary⟩, H, ?_, hHinside⟩
      exact hHshort.trans_le (hP.gap_mono (Nat.le_of_lt ((hHinside x hxB).1.trans hxd)))
  have hcert : SweepCertificate P (sweepStates P u) d G := by
    refine ⟨B₁, c, hcd, hinside c hcB, ?_, ?_, htype⟩
    · intro n hn
      have hstart := final_kept_above_start P (hB₁.2.1 n hn)
      exact ⟨by have := hP.start_three; omega, hbelow n hn c hcB⟩
    · change product B₁ = product (Icc (B₂.min' hB₂.1) (B₂.max' hB₂.1))
      rw [← hinterval]
      exact heq
  have helig : Eligible P (sweepStates P u) (P.start + u) G := by
    rw [hstage]
    exact ⟨hGstart, hinside d hdB, fun n hn => hGintact n hn u, Or.inr hcert⟩
  apply sweepStep_deletes_index P ⟨G, helig⟩
  change P.start + u ∈ sweepKept P (u + 1)
  rw [hstage]
  exact hB₂.2.1 d hdB (u + 1)

end Erdos421
