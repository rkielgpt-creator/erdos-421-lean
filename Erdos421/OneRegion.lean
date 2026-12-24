module

public import Erdos421.ScaleBound
public import Erdos421.RegionSeparation


@[expose] public section

namespace Erdos421
open Finset Filter Topology

noncomputable def logScale (x : ℝ) : ℝ := (Real.log x) ^ 2 / Real.log 2

theorem logScale_nonneg (x : ℝ) : 0 ≤ logScale x := by unfold logScale; positivity

theorem length_coefficient_bound {N : ℕ} (hN : 2 ≤ Real.log N) :
    (1 + (3 / 2 : ℝ) * Real.log N) * ((Nat.log 2 N : ℝ) + 1) ≤ 6 * logScale N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2u : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog := natLog_le_realLog N
  have hA : 1 + (3 / 2 : ℝ) * Real.log N ≤ 2 * Real.log N := by linarith
  have hB : (Nat.log 2 N : ℝ) + 1 ≤ 2 * Real.log N / Real.log 2 := by
    have hNL : Real.log 2 ≤ Real.log N := by linarith
    have hq : (1 : ℝ) ≤ Real.log N / Real.log 2 := (le_div_iff₀ hl2).mpr (by simpa using hNL)
    rw [mul_div_assoc]
    linarith
  have hm := mul_le_mul hA hB (by positivity) (by linarith : 0 ≤ 2 * Real.log N)
  have hL := logScale_nonneg (N : ℝ)
  have heq : 2 * Real.log N * (2 * Real.log N / Real.log 2) = 4 * logScale N := by
    unfold logScale
    ring
  rw [heq] at hm
  linarith

/-- Concrete scale separation on the localized lower span. The floor is included
because the packing argument counts an integer number of kept points. -/
theorem localized_connector_floor {N a x : ℕ} (hN : 100 ≤ Real.log N)
    (hNx : (N : ℝ) ^ (1 / 5 : ℝ) < x) (hax : (x : ℝ) / 2 < a) :
    144 * logScale N ≤ (⌊lambdaReal a⌋₊ : ℝ) := by
  have hnpos : (0 : ℝ) < N := by
    by_contra h
    have hnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hn0 : N = 0 := by exact_mod_cast (show (N : ℝ) = 0 by linarith)
    norm_num [hn0] at hN
  have hbase : (N : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (a : ℝ) := by linarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 5 : ℝ) / 2) hbase
  rw [Real.log_div (Real.rpow_pos_of_pos hnpos (1 / 5)).ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_rpow hnpos] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2u : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : (19 / 100 : ℝ) * Real.log N ≤ Real.log a := by linarith
  have hla0 : 0 ≤ (19 / 100 : ℝ) * Real.log N := by linarith
  have hsquare := mul_self_le_mul_self hla0 hla
  have hfloor := Nat.lt_floor_add_one (lambdaReal a)
  have hsmall : (5 / 2 : ℝ) ≤ logScale N := by
    apply (le_div_iff₀ hl2).mpr
    nlinarith [sq_nonneg (Real.log N - 100)]
  have hLam : (722 / 5 : ℝ) * logScale N ≤ lambdaReal a := by
    unfold logScale lambdaReal
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hl2).mpr
    nlinarith
  linarith

/-- Length in terms of the actual number of crossed permanent regions. -/
theorem certificate_length_by_regions (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d N : ℕ}
    (hcd : c ≤ d) (hdN : d ≤ N) (hlogN : 2 ≤ Real.log N)
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d))
    (hprime : ∃ p ∈ B, p.Prime) (hshort : ((d + 1 - c : ℕ) : ℝ) ≤ P.gapScale d) :
    ∃ S : Finset PrimeRegion,
      (∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) ∧
      (B.card : ℝ) ≤ 6 * ((S.card : ℝ) + 2) * logScale N := by
  have hxN := (hbelow _ (B.max'_mem hB.1) d (mem_Icc.mpr ⟨hcd, le_refl _⟩)).le.trans hdN
  have hcpos : 1 ≤ c := by
    have := hbelow _ (B.max'_mem hB.1) c (mem_Icc.mpr ⟨le_refl _, hcd⟩)
    omega
  have hBd : ∀ n ∈ B, n ≤ d := fun n hn =>
    (hbelow n hn d (mem_Icc.mpr ⟨hcd, le_refl _⟩)).le
  obtain ⟨S, hS, hsurp⟩ := final_collision_binary_surplus P hP hB hcpos hcd hBd heq
  have hτ : (B.card : ℝ) - ((d + 1 - c : ℕ) : ℝ) ≤
      ((S.card : ℝ) + 2) * ((Nat.log 2 N : ℝ) + 1) := by
    have hz := (le_abs_self ((B.card : ℤ) - (d + 1 - c : ℕ))).trans hsurp
    have hz' : (B.card : ℝ) - ((d + 1 - c : ℕ) : ℝ) ≤
        ((S.card : ℝ) + 2) * ((Nat.log 2 d : ℝ) + 1) := by exact_mod_cast hz
    exact hz'.trans (mul_le_mul_of_nonneg_left
      (by
        have h : (Nat.log 2 d : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast Nat.log_mono_right hdN
        linarith) (by positivity))
  have hsurplus := surplus_sign hB.1 (nonempty_Icc.mpr hcd) hbelow heq
  simp only [Nat.card_Icc] at hsurplus
  have hτ0 : 0 ≤ (B.card : ℝ) - ((d + 1 - c : ℕ) : ℝ) := by
    have hle : ((d + 1 - c : ℕ) : ℝ) ≤ B.card := by exact_mod_cast hsurplus.le
    linarith
  have hscale := certificate_scale_bound P hP hB hcd hbelow heq hprime hshort
  have hxstart := final_kept_above_start P (hB.2.1 _ (B.max'_mem hB.1))
  have hxpos : (0 : ℝ) < B.max' hB.1 := by
    have := hP.start_three
    exact_mod_cast (show 0 < B.max' hB.1 by omega)
  have hlog := Real.log_le_log hxpos (Nat.cast_le.mpr hxN)
  have hscaleN := hscale.trans (mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (by norm_num) hτ0))
  have hcoeff := length_coefficient_bound hlogN
  have hm := mul_le_mul_of_nonneg_left hτ
    (show 0 ≤ 1 + (3 / 2 : ℝ) * Real.log N by linarith)
  have hc := mul_le_mul_of_nonneg_left hcoeff (show (0 : ℝ) ≤ (S.card : ℝ) + 2 by positivity)
  refine ⟨S, hS, ?_⟩
  nlinarith

/-- At most one crossed permanent region, with the paper's `19 L(N)` length
bound, once localization and the short-upper-interval hypotheses hold. -/
theorem localized_certificate_one_region (n₀ : ℕ) (hP : LocalScales (manuscriptParameters n₀))
    {B : Finset ℕ} (hB : IsBlock (sweepFinal (manuscriptParameters n₀)) B) {c d N : ℕ}
    (hcd : c ≤ d) (hdN : d ≤ N) (hlogN : 100 ≤ Real.log N)
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d))
    (hprime : ∃ p ∈ B, p.Prime) (hshort : ((d + 1 - c : ℕ) : ℝ) ≤ ellReal d)
    (hNx : (N : ℝ) ^ (1 / 5 : ℝ) < B.max' hB.1)
    (hlocal : (B.max' hB.1 : ℝ) / 2 < B.min' hB.1) :
    ∃ S : Finset PrimeRegion,
      (∀ R, R ∈ S ↔ PermanentRegion (manuscriptParameters n₀) R ∧ Crosses B R) ∧
      S.card ≤ 1 ∧ (B.card : ℝ) ≤ 19 * logScale N := by
  obtain ⟨S, hS, hlength⟩ := certificate_length_by_regions (manuscriptParameters n₀) hP hB
    hcd hdN (by linarith) hbelow heq hprime hshort
  have hfloor := localized_connector_floor hlogN hNx hlocal
  have hsep := final_block_region_separation_budget (manuscriptParameters n₀) hP hB S hS
    (Nat.floor_le (lambdaReal_nonneg (B.min' hB.1 : ℝ)))
  have hL : 0 < logScale N := by unfold logScale; positivity
  have hcard : S.card ≤ 1 := by
    by_contra hh
    have hh2 : 2 ≤ S.card := by omega
    have hh' : (2 : ℝ) ≤ S.card := by exact_mod_cast hh2
    have hsep' : ((S.card : ℝ) - 1) * (⌊lambdaReal (B.min' hB.1 : ℝ)⌋₊ : ℝ) ≤ B.card := by
      have hs : (((S.card - 1 : ℕ) : ℝ)) * (⌊lambdaReal (B.min' hB.1 : ℝ)⌋₊ : ℝ) ≤ B.card := by
        exact_mod_cast hsep
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at hs
      exact hs
    have hmul := mul_le_mul_of_nonneg_left hfloor (by linarith : (0 : ℝ) ≤ (S.card : ℝ) - 1)
    have hhh := mul_le_mul_of_nonneg_right hh' hL.le
    nlinarith
  refine ⟨S, hS, hcard, ?_⟩
  have hc : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have hm := mul_le_mul_of_nonneg_right hc hL.le
  nlinarith

end Erdos421
