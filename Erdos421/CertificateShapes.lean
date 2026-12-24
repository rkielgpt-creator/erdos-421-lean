module

public import Erdos421.OneRegion
public import Erdos421.PolynomialForms


@[expose] public section

namespace Erdos421
open Finset Filter Topology

theorem eventually_logScale_small :
    ∀ᶠ N : ℕ in atTop, 38 * logScale N < ellReal N := by
  have h := (lambdaReal_div_rpow_tendsto_zero
    (show 0 < manuscriptTheta by norm_num [manuscriptTheta])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with N hN hsmall
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp := Real.rpow_pos_of_pos hnpos manuscriptTheta
  have hm := (div_lt_iff₀ hp).mp hsmall
  have hL := logScale_nonneg (N : ℝ)
  have heq : lambdaReal N = 4000 * logScale N := by unfold lambdaReal logScale; ring
  rw [heq] at hm
  unfold ellReal
  linarith

/-- One-region reduction for actual short type II certificates under the seed. -/
theorem eventually_typeTwo_certificate_one_region (M : ℝ) (hM : 0 ≤ M)
    (hJ : JiaBound (1 / 16 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n₀ u : ℕ, ∀ B : Finset ℕ, ∀ c : ℕ, ∀ G : PrimeGap,
      ∀ htype : CertificateTypeTwo (manuscriptParameters n₀)
        (sweepStates (manuscriptParameters n₀) u) (n₀ + u) B,
      LocalScales (manuscriptParameters n₀) → BufferedSeed (manuscriptParameters n₀) N M →
      n₀ + u ≤ N → c ≤ n₀ + u → G.Contains c → G.Contains (n₀ + u) →
      G.width < ellReal G.left → (∀ n ∈ B, 2 ≤ n ∧ n < c) →
      product B = product (Icc c (n₀ + u)) → (∃ p ∈ B, p.Prime) →
      (N : ℝ) ^ (1 / 5 : ℝ) < B.max' htype.1.1 →
      ∃ S : Finset PrimeRegion,
        (∀ R, R ∈ S ↔ PermanentRegion (manuscriptParameters n₀) R ∧ Crosses B R) ∧
        S.card ≤ 1 ∧ (B.card : ℝ) ≤ 19 * logScale N := by
  have hlog : ∀ᶠ N : ℕ in atTop, 100 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 100
  filter_upwards [eventually_typeTwo_certificate_localized M hM hJ, hlog] with N hN hlog
  intro n₀ u B c G htype hP hseed hdN hcd hcG hdG hshort hpos heq hprime hNx
  have hlocal := hN n₀ u B c G htype hP hseed hdN hcd hcG hdG hshort hpos heq hprime hNx
  have hB := typeTwo_is_final_block (manuscriptParameters n₀) hP htype
  have hbelow : Below B (Icc c (n₀ + u)) := by
    intro n hn m hm
    exact (hpos n hn).2.trans_le (mem_Icc.mp hm).1
  have hinside : ∀ n ∈ Icc c (n₀ + u), G.Contains n := by
    intro n hn
    obtain ⟨hcn, hnd⟩ := mem_Icc.mp hn
    exact ⟨hcG.1.trans_le hcn, hnd.trans_lt hdG.2⟩
  have hlen := block_card_lt_gap_width hinside
  simp only [Nat.card_Icc] at hlen
  have hscale := ellReal_nat_mono hdG.1.le
  exact localized_certificate_one_region n₀ hP hB hcd hdN hlog hbelow heq hprime
    (hlen.le.trans (hshort.le.trans hscale)) hNx hlocal

/-- Canonical geometric alternatives after the one-region reduction. -/
theorem block_shapes_of_one_region (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {S : Finset PrimeRegion}
    (hS : ∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) (hcard : S.card ≤ 1) :
    B = Icc (B.min' hB.1) (B.max' hB.1) ∨
      ∃ R : PrimeRegion, ∃ k₁ k₂ : ℕ, PermanentRegion P R ∧ Crosses B R ∧
        0 < k₁ ∧ 0 < k₂ ∧ k₁ ≤ R.left ∧ B.card = k₁ + k₂ ∧
        B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1) := by
  classical
  by_cases hzero : S = ∅
  · left
    apply final_block_no_regions_interval P hP hB
    intro R hR hcross
    have := (hS R).mpr ⟨hR, hcross⟩
    simp [hzero] at this
  · have hone : S.card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hzero); omega
    obtain ⟨R, hR⟩ := card_eq_one.mp hone
    have hmem : R ∈ S := by simp [hR]
    obtain ⟨hperm, hcross⟩ := (hS R).mp hmem
    have honly : ∀ Q, PermanentRegion P Q → Crosses B Q → Q = R := by
      intro Q hQ hcrossQ
      have := (hS Q).mpr ⟨hQ, hcrossQ⟩
      simpa only [hR, mem_singleton] using this
    obtain ⟨k₁, k₂, hk₁, hk₂, hkleft, hpin, hlen⟩ :=
      final_block_one_region_pinned P hP hB hperm hcross honly
    exact Or.inr ⟨R, k₁, k₂, hperm, hcross, hk₁, hk₂, hkleft, hlen, hpin⟩

/-- In the crossed-region case the exact product identity is a point of the
polynomial family already proved to have no affine-line parameterization. -/
theorem one_region_polynomial_certificate (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {S : Finset PrimeRegion}
    (hS : ∀ R, R ∈ S ↔ PermanentRegion P R ∧ Crosses B R) (hcard : S.card ≤ 1)
    {c d : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d)
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d)) :
    B = Icc (B.min' hB.1) (B.max' hB.1) ∨
      ∃ R : PrimeRegion, ∃ k₁ k₂ : ℕ, PermanentRegion P R ∧
        0 < k₁ ∧ 0 < k₂ ∧ k₁ ≤ R.left ∧ B.card = k₁ + k₂ ∧ d + 1 - c < k₁ + k₂ ∧
        B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1) ∧
        (linearProduct (lowerOffsets (K := ℤ) k₁ k₂ (R.right - R.left - 1))).eval (R.left : ℤ) =
          (linearProduct (upperOffsets (K := ℤ) (d + 1 - c))).eval (c : ℤ) := by
  rcases block_shapes_of_one_region P hP hB hS hcard with h | ⟨R, k₁, k₂, hp, _, hk₁, hk₂, hkl, hlen, hpin⟩
  · exact Or.inl h
  · have hsurp := surplus_sign hB.1 (nonempty_Icc.mpr hcd) hbelow heq
    simp only [Nat.card_Icc, hlen] at hsurp
    exact Or.inr ⟨R, k₁, k₂, hp, hk₁, hk₂, hkl, hlen, hsurp, hpin,
      pinned_product_polynomial_equation hkl hc hcd hpin heq⟩

end Erdos421
