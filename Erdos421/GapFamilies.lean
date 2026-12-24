module

public import Erdos421.LongGapLimits


@[expose] public section

namespace Erdos421
open Finset Filter Topology

noncomputable def gapAfter (p : ℕ) (hp : p.Prime) : PrimeGap := by
  have hex := Nat.exists_infinite_primes (p + 1)
  let q := Nat.find hex
  have hq : p + 1 ≤ q ∧ q.Prime := Nat.find_spec hex
  exact {
    left := p
    right := q
    left_prime := hp
    right_prime := hq.2
    ordered := by omega
    no_prime := by
      intro n hpn hnq hn
      have hmin : q ≤ n := Nat.find_min' hex ⟨by omega, hn⟩
      change n < q at hnq
      omega
  }

theorem gapAfter_left (p : ℕ) (hp : p.Prime) : (gapAfter p hp).left = p := rfl

theorem PrimeGap.eq_of_left {G H : PrimeGap} (hl : G.left = H.left) : G = H := by
  apply PrimeGap.ext_endpoints hl
  apply le_antisymm
  · by_contra h
    exact G.no_prime H.right (by rw [hl]; exact H.ordered) (by omega) H.right_prime
  · by_contra h
    exact H.no_prime G.right (by rw [← hl]; exact G.ordered) (by omega) G.right_prime

/-- All ordinary gaps with left endpoint at most N, represented without any
bound on the size of the right endpoint. -/
noncomputable def gapsThrough (N : ℕ) : Finset PrimeGap := by
  classical
  let primes := (Icc 2 N).filter Nat.Prime
  exact primes.attach.image (fun p => gapAfter p.val (mem_filter.mp p.property).2)

theorem mem_gapsThrough {N : ℕ} {G : PrimeGap} : G ∈ gapsThrough N ↔ G.left ≤ N := by
  classical
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := mem_image.mp h
    rw [← hp]
    exact (mem_Icc.mp (mem_filter.mp p.property).1).2
  · intro h
    let p : {n // n ∈ (Icc 2 N).filter Nat.Prime} :=
      ⟨G.left, mem_filter.mpr ⟨mem_Icc.mpr ⟨G.left_prime.two_le, h⟩, G.left_prime⟩⟩
    apply mem_image.mpr
    refine ⟨p, mem_attach _ _, ?_⟩
    exact PrimeGap.eq_of_left rfl

noncomputable def longShellGaps (θ : ℝ) (N : ℕ) : Finset PrimeGap := by
  classical
  exact (gapsThrough N).filter (fun G => N ≤ 4 * G.left ∧ 2 * (G.left : ℝ) ^ θ ≤ G.width)

noncomputable def longGapsLocated (θ : ℝ) (N : ℕ) : Finset PrimeGap := by
  classical
  exact (gapsThrough N).filter (fun G => N / 2 < G.left ∧ 2 * (G.left : ℝ) ^ θ ≤ G.width)

noncomputable def longGapsMeeting (θ : ℝ) (N : ℕ) : Finset PrimeGap := by
  classical
  exact (gapsThrough N).filter (fun G =>
    (∃ n ∈ Ioc (N / 2) N, G.Contains n) ∧ 2 * (G.left : ℝ) ^ θ ≤ G.width)

noncomputable def longInteriorShell (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (N / 2) N).filter (fun n => ∃ G : PrimeGap,
    G.Contains n ∧ 2 * (G.left : ℝ) ^ θ ≤ G.width)

theorem longShellGaps_family (θ : ℝ) : LongShellFamily θ (longShellGaps θ) := by
  classical
  intro N _ G hG
  obtain ⟨hGN, hlo, hlong⟩ := mem_filter.mp hG
  exact ⟨hlo, mem_gapsThrough.mp hGN, hlong⟩

theorem longGapsLocated_subset (θ : ℝ) (N : ℕ) : longGapsLocated θ N ⊆ longShellGaps θ N := by
  classical
  intro G hG
  obtain ⟨hGN, hlo, hlong⟩ := mem_filter.mp hG
  exact mem_filter.mpr ⟨hGN, by omega, hlong⟩

theorem longGapsMeeting_subset (θ : ℝ) (N : ℕ) : longGapsMeeting θ N ⊆ longShellGaps θ N := by
  classical
  intro G hG
  have hG' : G ∈ gapsThrough N ∧ (∃ n ∈ Ioc (N / 2) N, G.Contains n) ∧
      2 * (G.left : ℝ) ^ θ ≤ G.width := by
    simpa only [longGapsMeeting, mem_filter] using hG
  obtain ⟨hGN, ⟨n, hn, hnG⟩, hlong⟩ := hG'
  exact mem_filter.mpr ⟨hGN, (gap_meeting_shell_left_bounds hn hnG).1, hlong⟩

theorem longInteriorShell_subset (θ : ℝ) (N : ℕ) :
    longInteriorShell θ N ⊆ gapMassNumbers (longShellGaps θ N) N := by
  classical
  intro n hn
  obtain ⟨hnI, G, hnG, hlong⟩ := mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := gap_meeting_shell_left_bounds hnI hnG
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_, (mem_Ioc.mp hnI).2⟩, G, ?_, hnG⟩
  · have := (mem_Ioc.mp hnI).1
    omega
  · exact mem_filter.mpr ⟨mem_gapsThrough.mpr hhi, hlo, hlong⟩

theorem longInteriorShell_density_zero_of_jia {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hJ : JiaBound θ) :
    Tendsto (fun N : ℕ => ((longInteriorShell θ N).card : ℝ) / N) atTop (𝓝 0) := by
  apply squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    (long_gap_mass_density_zero_of_jia hθ0 hθ (longShellGaps_family θ) hJ)
  intro N
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (longInteriorShell_subset θ N))) (Nat.cast_nonneg N)

theorem long_gap_both_counts_power_saving {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hα : 1 - θ < α) :
    Tendsto (fun N : ℕ => (((longGapsLocated θ N).card + (longGapsMeeting θ N).card : ℕ) : ℝ) /
      (N : ℝ) ^ α) atTop (𝓝 0) := by
  have hz := (long_gap_count_power_saving hθ0 hθ hα (longShellGaps_family θ)).const_mul 2
  simp only [mul_zero] at hz
  apply squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _ hz
  intro N
  have ha := card_le_card (longGapsLocated_subset θ N)
  have hb := card_le_card (longGapsMeeting_subset θ N)
  have h : (longGapsLocated θ N).card + (longGapsMeeting θ N).card ≤ 2 * (longShellGaps θ N).card := by omega
  have h' : (((longGapsLocated θ N).card + (longGapsMeeting θ N).card : ℕ) : ℝ) ≤
      2 * ((longShellGaps θ N).card : ℝ) := by exact_mod_cast h
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h' (Real.rpow_nonneg (Nat.cast_nonneg N) α)

/-- The quantitative count and mass conclusions of the paper's long-gap lemma,
with the Jia exceptional-set bound displayed as the undischarged hypothesis. -/
theorem long_gap_shell_bounds_of_jia {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 8)
    (hJ : JiaBound θ) :
    ∃ B C : ℝ, 10 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((((longGapsLocated θ N).card + (longGapsMeeting θ N).card : ℕ) : ℝ) ≤
        C * (N : ℝ) ^ (1 - θ) * (Real.log N) ^ (-B)) ∧
      (((longInteriorShell θ N).card : ℝ) ≤ C * (N : ℝ) * (Real.log N) ^ (-B)) := by
  obtain ⟨B, C, hB, hC, M, _, hbound⟩ := hJ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_large_rpow hθ0)
  refine ⟨B, 64 * C, hB, by positivity, max M (max K 2), by omega, ?_⟩
  intro N hN
  have hNM : M ≤ N := by omega
  have hNK : K ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogs : Real.log (N : ℝ) ≤ Real.log ((3 * N : ℕ) : ℝ) :=
    Real.log_le_log hNpos (by exact_mod_cast (show N ≤ 3 * N by omega))
  have hlogpow := Real.rpow_le_rpow_of_nonpos hlogpos hlogs (show -B ≤ 0 by linarith)
  let L := (Real.log (N : ℝ)) ^ (-B)
  have hEN : (exceptionalCount θ N : ℝ) ≤ C * (N : ℝ) * L := hbound N hNM
  have hE3 : (exceptionalCount θ (3 * N) : ℝ) ≤ 3 * C * (N : ℝ) * L := by
    calc
      _ ≤ C * ((3 * N : ℕ) : ℝ) * (Real.log ((3 * N : ℕ) : ℝ)) ^ (-B) :=
        hbound (3 * N) (by omega)
      _ ≤ C * ((3 * N : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ = 3 * C * (N : ℝ) * L := by push_cast; ring
  have hnonneg : 0 ≤ C * (N : ℝ) * L := by dsimp only [L]; positivity
  have hfamily := longShellGaps_family θ N hN1
  have hscaled := long_gap_count_scaled hθ0.le hθ (longShellGaps θ N) hN1 (hK N hNK)
    (fun G hG => (hfamily G hG).1) (fun G hG => (hfamily G hG).2.1)
    (fun G hG => (hfamily G hG).2.2)
  constructor
  · have ha := card_le_card (longGapsLocated_subset θ N)
    have hb := card_le_card (longGapsMeeting_subset θ N)
    have hsum : (((longGapsLocated θ N).card + (longGapsMeeting θ N).card : ℕ) : ℝ) ≤
        2 * ((longShellGaps θ N).card : ℝ) := by exact_mod_cast (show
          (longGapsLocated θ N).card + (longGapsMeeting θ N).card ≤
            2 * (longShellGaps θ N).card by omega)
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hNpos.le θ)
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hNpos θ)).mp
    have hid : (64 * C * (N : ℝ) ^ (1 - θ) * L) * (N : ℝ) ^ θ = 64 * C * N * L := by
      calc
        _ = 64 * C * ((N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ) * L := by ring
        _ = 64 * C * N * L := by rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    rw [mul_comm ((N : ℝ)^θ), mul_comm ((N : ℝ)^θ)]
    change _ ≤ (64 * C * (N : ℝ) ^ (1 - θ) * L) * (N : ℝ) ^ θ
    rw [hid]
    nlinarith
  · have hm := long_gap_mass_from_exceptional hθ0.le hθ (longShellGaps θ N) hN1 (hK N hNK)
      (fun G hG => (hfamily G hG).1) (fun G hG => (hfamily G hG).2.1)
      (fun G hG => (hfamily G hG).2.2)
    have hi := (card_le_card (longInteriorShell_subset θ N)).trans hm
    have hi' : ((longInteriorShell θ N).card : ℝ) ≤
        (exceptionalCount θ N : ℝ) + 16 * exceptionalCount θ (3 * N) := by exact_mod_cast hi
    change _ ≤ 64 * C * (N : ℝ) * L
    nlinarith

end Erdos421
