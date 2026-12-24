module

public import Erdos421.AnalyticObligations
public import Erdos421.PinnedCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

namespace Erdos421
open Finset Polynomial Filter
open scoped Classical

noncomputable def collisionCurvePoints (F G : ℤ[X]) (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 0 N).product (Icc 0 N)).filter (fun xy => F.eval (xy.1 : ℤ) = G.eval (xy.2 : ℤ))

theorem collisionCurvePoints_card (F G : ℤ[X]) (N : ℕ) :
    (collisionCurvePoints F G N).card = curvePointCount F G N := rfl

noncomputable def curveFamilyUpperCandidates {ι : Type*} (S : Finset ι)
    (F G : ι → ℤ[X]) (length : ι → ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  S.biUnion (fun i => (collisionCurvePoints (F i) (G i) N).image (fun xy => (xy.2, length i)))

theorem curveFamilyUpperCandidates_card {ι : Type*} (S : Finset ι)
    (F G : ι → ℤ[X]) (length : ι → ℕ) (N : ℕ) :
    (curveFamilyUpperCandidates S F G length N).card ≤ ∑ i ∈ S, curvePointCount (F i) (G i) N := by
  classical
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (collisionCurvePoints_card (F i) (G i) N).le

/-- A uniform bound obtained by splitting the degree at 12. It is weaker than
the paper's final curve sum but still gives the powers needed for density. -/
noncomputable def curveDegreeBudget (N : ℕ) (Q : ℝ) : ℝ :=
  Q * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N + 1) +
    11 ^ (5 : ℕ) * (N : ℝ) ^ (1 / 3 : ℝ) + Q ^ (5 : ℕ) * (N : ℝ) ^ (1 / 12 : ℝ)

theorem reciprocal_degree_budget {N k : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hk : 3 ≤ k)
    (hkQ : (k : ℝ) ≤ Q) :
    (k : ℝ) ^ (5 : ℕ) * (N : ℝ) ^ (1 / (k : ℝ)) ≤
      11 ^ (5 : ℕ) * (N : ℝ) ^ (1 / 3 : ℝ) + Q ^ (5 : ℕ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hQ : 0 ≤ Q := (Nat.cast_nonneg k).trans hkQ
  have hp (r : ℝ) : 0 ≤ (N : ℝ) ^ r := Real.rpow_nonneg (by positivity) r
  by_cases h12 : 12 ≤ k
  · have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast h12
    have hrec : 1 / (k : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hk12
    have hr := Real.rpow_le_rpow_of_exponent_le hn hrec
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg k) hkQ 5
    have hm := mul_le_mul hpow hr (hp _) (pow_nonneg hQ 5)
    exact hm.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hp _)))
  · have hk11 : (k : ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
    have hrec : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3
    have hr := Real.rpow_le_rpow_of_exponent_le hn hrec
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg k) hk11 5
    have hm := mul_le_mul hpow hr (hp _) (by norm_num : (0 : ℝ) ≤ 11 ^ (5 : ℕ))
    exact hm.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hQ 5) (hp _)))

theorem curveDegreeBudget_nonneg {N : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hQ : 0 ≤ Q) :
    0 ≤ curveDegreeBudget N Q := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg hn
  unfold curveDegreeBudget
  positivity

/-- The analytic source is an explicit hypothesis, not an axiom. -/
theorem eventually_collision_curve_degree_budget {θ : ℝ} (hcurve : CollisionCurveBound θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ F G : ℤ[X], ∀ Q : ℝ,
      2 ≤ G.natDegree → G.natDegree < F.natDegree →
      (F.natDegree : ℝ) ≤ Q → Q ≤ 2 * (N : ℝ) ^ θ →
      (curvePointCount F G N : ℝ) ≤ C * curveDegreeBudget N Q := by
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hcurve
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro F G Q hG hGF hFQ hQ
  have hN1 : 1 ≤ N := by omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hk : 3 ≤ F.natDegree := by omega
  have h := hbound N hN F G hG hGF (hFQ.trans hQ)
  have hp := reciprocal_degree_budget hN1 hk hFQ
  have hl : 0 ≤ Real.log N + 1 := by have := Real.log_nonneg hn; linarith
  have hm : (F.natDegree : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N + 1) ≤
      Q * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N + 1) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFQ (Real.rpow_nonneg (by positivity) _)) hl
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold curveDegreeBudget
  linarith

noncomputable def ordinaryCurveParameters (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 3 L).product (Icc 2 L)).filter (fun km => km.2 < km.1)

noncomputable def ordinaryCurveCandidates (N L : ℕ) : Finset (ℕ × ℕ) :=
  curveFamilyUpperCandidates (ordinaryCurveParameters L)
    (fun km => linearProduct (lowerOffsets (K := ℤ) km.1 0 0))
    (fun km => linearProduct (upperOffsets (K := ℤ) km.2)) Prod.snd N

theorem ordinaryCurveParameters_card (L : ℕ) : (ordinaryCurveParameters L).card ≤ L ^ 2 := by
  have h := card_filter_le ((Icc 3 L).product (Icc 2 L)) (fun km => km.2 < km.1)
  simp only [finset_product_card, Nat.card_Icc] at h
  have h3 : L + 1 - 3 ≤ L := by omega
  have h2 : L + 1 - 2 ≤ L := by omega
  exact h.trans (by simpa only [pow_two] using Nat.mul_le_mul h3 h2)

theorem eventually_ordinaryCurveCandidates_bound {θ : ℝ} (hcurve : CollisionCurveBound θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      (L : ℝ) ≤ 2 * (N : ℝ) ^ θ →
      ((ordinaryCurveCandidates N L).card : ℝ) ≤ (L : ℝ) ^ 2 * C * curveDegreeBudget N L := by
  obtain ⟨C, hC, hbound⟩ := eventually_collision_curve_degree_budget hcurve
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  intro L hL
  have hfamily := curveFamilyUpperCandidates_card (ordinaryCurveParameters L)
    (fun km => linearProduct (lowerOffsets (K := ℤ) km.1 0 0))
    (fun km => linearProduct (upperOffsets (K := ℤ) km.2)) Prod.snd N
  have hpoint : ∀ km ∈ ordinaryCurveParameters L,
      (curvePointCount (linearProduct (lowerOffsets (K := ℤ) km.1 0 0))
        (linearProduct (upperOffsets (K := ℤ) km.2)) N : ℝ) ≤ C * curveDegreeBudget N L := by
    intro km hkm
    obtain ⟨hbox, hlt⟩ := mem_filter.mp hkm
    obtain ⟨hk, hm⟩ := mem_product.mp hbox
    apply hN _ _ L
    · simpa [linearProduct_natDegree, upperOffsets] using (mem_Icc.mp hm).1
    · simpa [linearProduct_natDegree, lowerOffsets, upperOffsets] using hlt
    · simpa [linearProduct_natDegree, lowerOffsets] using (Nat.cast_le.mpr (mem_Icc.mp hk).2 : (km.1 : ℝ) ≤ L)
    · exact hL
  have hsum := sum_le_sum hpoint
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hc : ((ordinaryCurveParameters L).card : ℝ) ≤ (L : ℝ) ^ 2 := by
    exact_mod_cast ordinaryCurveParameters_card L
  have hnon := mul_nonneg hC.le (curveDegreeBudget_nonneg hN1 (Nat.cast_nonneg L))
  calc
    ((ordinaryCurveCandidates N L).card : ℝ) ≤ ∑ km ∈ ordinaryCurveParameters L,
        (curvePointCount (linearProduct (lowerOffsets (K := ℤ) km.1 0 0))
          (linearProduct (upperOffsets (K := ℤ) km.2)) N : ℝ) := by exact_mod_cast hfamily
    _ ≤ ((ordinaryCurveParameters L).card : ℝ) * (C * curveDegreeBudget N L) := hsum
    _ ≤ (L : ℝ) ^ 2 * (C * curveDegreeBudget N L) := mul_le_mul_of_nonneg_right hc hnon
    _ = _ := by ring

noncomputable def pinnedCurveParameters (K T : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Icc 1 K).product (Icc 1 K)).product ((Icc 2 (2 * K)).product (Icc 0 T))).filter
    (fun z => z.2.1 < z.1.1 + z.1.2)

noncomputable def pinnedCurveCandidates (N K T : ℕ) : Finset (ℕ × ℕ) :=
  curveFamilyUpperCandidates (pinnedCurveParameters K T)
    (fun z => linearProduct (lowerOffsets (K := ℤ) z.1.1 z.1.2 z.2.2))
    (fun z => linearProduct (upperOffsets (K := ℤ) z.2.1)) (fun z => z.2.1) N

theorem pinnedCurveParameters_card (K T : ℕ) :
    (pinnedCurveParameters K T).card ≤ K ^ 2 * (2 * K) * (T + 1) := by
  have h := card_filter_le (((Icc 1 K).product (Icc 1 K)).product
    ((Icc 2 (2 * K)).product (Icc 0 T))) (fun z => z.2.1 < z.1.1 + z.1.2)
  simp only [finset_product_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.sub_zero] at h
  have hm : 2 * K + 1 - 2 ≤ 2 * K := by omega
  have hb := Nat.mul_le_mul_left (K * K) (Nat.mul_le_mul_right (T + 1) hm)
  exact h.trans (by simpa only [pow_two, mul_assoc] using hb)

theorem eventually_pinnedCurveCandidates_bound {θ : ℝ} (hcurve : CollisionCurveBound θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K T : ℕ,
      2 * (K : ℝ) ≤ 2 * (N : ℝ) ^ θ →
      ((pinnedCurveCandidates N K T).card : ℝ) ≤
        (K : ℝ) ^ 2 * (2 * K) * (T + 1) * C * curveDegreeBudget N (2 * K) := by
  obtain ⟨C, hC, hbound⟩ := eventually_collision_curve_degree_budget hcurve
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  intro K T hK
  have hfamily := curveFamilyUpperCandidates_card (pinnedCurveParameters K T)
    (fun z => linearProduct (lowerOffsets (K := ℤ) z.1.1 z.1.2 z.2.2))
    (fun z => linearProduct (upperOffsets (K := ℤ) z.2.1)) (fun z => z.2.1) N
  have hpoint : ∀ z ∈ pinnedCurveParameters K T,
      (curvePointCount (linearProduct (lowerOffsets (K := ℤ) z.1.1 z.1.2 z.2.2))
        (linearProduct (upperOffsets (K := ℤ) z.2.1)) N : ℝ) ≤ C * curveDegreeBudget N (2 * K) := by
    intro z hz
    obtain ⟨hbox, hlt⟩ := mem_filter.mp hz
    obtain ⟨hks, hmg⟩ := mem_product.mp hbox
    obtain ⟨hk₁, hk₂⟩ := mem_product.mp hks
    obtain ⟨hm, _⟩ := mem_product.mp hmg
    apply hN _ _ (2 * K)
    · simpa [linearProduct_natDegree, upperOffsets] using (mem_Icc.mp hm).1
    · simpa [linearProduct_natDegree, lowerOffsets, upperOffsets] using hlt
    · simp only [linearProduct_natDegree, lowerOffsets, List.length_append, List.length_map, List.length_range]
      have h1 : (z.1.1 : ℝ) ≤ K := Nat.cast_le.mpr (mem_Icc.mp hk₁).2
      have h2 : (z.1.2 : ℝ) ≤ K := Nat.cast_le.mpr (mem_Icc.mp hk₂).2
      push_cast
      linarith
    · exact hK
  have hsum := sum_le_sum hpoint
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hc : ((pinnedCurveParameters K T).card : ℝ) ≤ (K : ℝ) ^ 2 * (2 * K) * (T + 1) := by
    exact_mod_cast pinnedCurveParameters_card K T
  have hnon := mul_nonneg hC.le (curveDegreeBudget_nonneg hN1 (by positivity : (0 : ℝ) ≤ 2 * K))
  calc
    ((pinnedCurveCandidates N K T).card : ℝ) ≤ ∑ z ∈ pinnedCurveParameters K T,
        (curvePointCount (linearProduct (lowerOffsets (K := ℤ) z.1.1 z.1.2 z.2.2))
          (linearProduct (upperOffsets (K := ℤ) z.2.1)) N : ℝ) := by exact_mod_cast hfamily
    _ ≤ ((pinnedCurveParameters K T).card : ℝ) * (C * curveDegreeBudget N (2 * K)) := hsum
    _ ≤ (K : ℝ) ^ 2 * (2 * K) * (T + 1) * (C * curveDegreeBudget N (2 * K)) :=
      mul_le_mul_of_nonneg_right hc hnon
    _ = _ := by ring

/-- Ordinary certificates are counted by the finite curve family. -/
theorem ordinary_curve_certificate_mem {x k c d N L : ℕ}
    (hkx : k ≤ x) (hc : 1 ≤ c) (hcd : c ≤ d) (hxN : x ≤ N) (hdN : d ≤ N)
    (hm : 2 ≤ d + 1 - c) (hmk : d + 1 - c < k) (hkL : k ≤ L)
    (heq : product (Icc (x - k + 1) x) = product (Icc c d)) :
    (c, d + 1 - c) ∈ ordinaryCurveCandidates N L := by
  classical
  have hparams : (k, d + 1 - c) ∈ ordinaryCurveParameters L := by
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hkL⟩,
      mem_Icc.mpr ⟨hm, by omega⟩⟩, hmk⟩
  apply mem_biUnion.mpr
  refine ⟨(k, d + 1 - c), hparams, mem_image.mpr ⟨(x, c), ?_, rfl⟩⟩
  apply mem_filter.mpr
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hxN⟩,
    mem_Icc.mpr ⟨Nat.zero_le _, hcd.trans hdN⟩⟩,
    interval_product_polynomial_equation hkx hc hcd heq⟩

/-- Pinned certificates with a small hole are counted by the finite curve family. -/
theorem pinned_curve_certificate_mem {B : Finset ℕ} {R : PrimeRegion}
    {k₁ k₂ c d N K T : ℕ} (hkleft : k₁ ≤ R.left)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₁K : k₁ ≤ K) (hk₂K : k₂ ≤ K)
    (hsize : R.right - R.left - 1 ≤ T) (hleftN : R.left ≤ N)
    (hc : 1 ≤ c) (hcd : c ≤ d) (hdN : d ≤ N)
    (hm : 2 ≤ d + 1 - c) (hmk : d + 1 - c < k₁ + k₂)
    (hpin : B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1))
    (heq : product B = product (Icc c d)) :
    (c, d + 1 - c) ∈ pinnedCurveCandidates N K T := by
  classical
  have hparams : ((k₁, k₂), (d + 1 - c, R.right - R.left - 1)) ∈ pinnedCurveParameters K T := by
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk₁, hk₁K⟩, mem_Icc.mpr ⟨hk₂, hk₂K⟩⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hm, by change d + 1 - c ≤ 2 * K; omega⟩, mem_Icc.mpr ⟨Nat.zero_le _, hsize⟩⟩⟩, hmk⟩
  apply mem_biUnion.mpr
  refine ⟨((k₁, k₂), (d + 1 - c, R.right - R.left - 1)), hparams,
    mem_image.mpr ⟨(R.left, c), ?_, rfl⟩⟩
  apply mem_filter.mpr
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hleftN⟩,
    mem_Icc.mpr ⟨Nat.zero_le _, hcd.trans hdN⟩⟩,
    pinned_product_polynomial_equation hkleft hc hcd hpin heq⟩

end Erdos421
