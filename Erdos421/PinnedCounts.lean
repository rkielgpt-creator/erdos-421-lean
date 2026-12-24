module

public import Erdos421.ElementaryCounts
public import Mathlib.Data.Fintype.OfMap


@[expose] public section

namespace Erdos421
open Finset
open scoped Classical

theorem finset_product_card {α β : Type*} (S : Finset α) (T : Finset β) :
    (S.product T).card = S.card * T.card := Finset.card_product S T

noncomputable def boundedPrimeRegions (N : ℕ) : Finset PrimeRegion := by
  classical
  let f : {R : PrimeRegion // R.right ≤ N} → Fin (N + 1) × Fin (N + 1) := fun R =>
    (⟨R.val.left, by have := R.val.ordered; have := R.property; omega⟩,
     ⟨R.val.right, by have := R.property; omega⟩)
  have hf : Function.Injective f := by
    intro R Q h
    apply Subtype.ext
    apply PrimeRegion.ext_endpoints
    · exact congrArg Fin.val (congrArg Prod.fst h)
    · exact congrArg Fin.val (congrArg Prod.snd h)
  letI := Fintype.ofInjective f hf
  exact (Finset.univ : Finset {R : PrimeRegion // R.right ≤ N}).image Subtype.val

theorem mem_boundedPrimeRegions (N : ℕ) (R : PrimeRegion) : R ∈ boundedPrimeRegions N ↔ R.right ≤ N := by
  classical
  simp only [boundedPrimeRegions, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨Q, hQ⟩
    exact hQ ▸ Q.property
  · intro h
    exact ⟨⟨R, h⟩, rfl⟩

noncomputable def largePermanentRegions (P : SweepParameters) (N T : ℕ) : Finset PrimeRegion := by
  classical
  exact (boundedPrimeRegions N).filter (fun R => PermanentRegion P R ∧ T ≤ R.right - R.left - 1)

theorem largePermanentRegions_budget (P : SweepParameters) (N T : ℕ) :
    (largePermanentRegions P N T).card * T ≤ N := by
  classical
  have h := large_permanent_region_count P (largePermanentRegions P N T) N (T : ℝ)
    (fun R hR => (mem_filter.mp hR).2.1)
    (fun R hR => (mem_boundedPrimeRegions N R).mp (mem_filter.mp hR).1)
    (fun R hR => Nat.cast_le.mpr (mem_filter.mp hR).2.2)
  exact_mod_cast h

/-- The pinned lower set determined by its left prime, hole size and run lengths. -/
def pinnedSet (p g k₁ k₂ : ℕ) : Finset ℕ :=
  Icc (p - k₁ + 1) p ∪ Icc (p + g + 1) (p + g + k₂)

noncomputable def smallPinnedUnitCandidates (N T K : ℕ) : Finset ℕ := by
  classical
  exact (((Icc 1 (Nat.sqrt N)).product (Icc 0 T)).product ((Icc 1 K).product (Icc 1 K))).image
    (fun z => product (pinnedSet z.1.1 z.1.2 z.2.1 z.2.2))

theorem smallPinnedUnitCandidates_card (N T K : ℕ) :
    (smallPinnedUnitCandidates N T K).card ≤ Nat.sqrt N * (T + 1) * K ^ 2 := by
  classical
  have hc : ((((Icc 1 (Nat.sqrt N)).product (Icc 0 T)).product
      ((Icc 1 K).product (Icc 1 K))).card) = Nat.sqrt N * (T + 1) * K ^ 2 := by
    simp only [finset_product_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.sub_zero, pow_two]
  exact card_image_le.trans hc.le

theorem small_pinned_unit_mem {B : Finset ℕ} {R : PrimeRegion} {k₁ k₂ d N T K : ℕ}
    (hpos : ∀ n ∈ B, 1 ≤ n) (hl : R.left ∈ B) (hr : R.right ∈ B)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₁K : k₁ ≤ K) (hk₂K : k₂ ≤ K)
    (hsize : R.right - R.left - 1 ≤ T)
    (hpin : B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1))
    (heq : product B = d) (hdN : d ≤ N) : d ∈ smallPinnedUnitCandidates N T K := by
  classical
  have hsqrt := unit_pinned_left_sqrt hpos hl hr heq hdN
  have hp1 : 1 ≤ R.left := R.left_prime.pos
  have hg : R.left + (R.right - R.left - 1) + 1 = R.right := by have := R.ordered; omega
  apply mem_image.mpr
  refine ⟨((R.left, R.right - R.left - 1), (k₁, k₂)), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp1, hsqrt⟩,
      mem_Icc.mpr ⟨Nat.zero_le _, hsize⟩⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hk₁, hk₁K⟩, mem_Icc.mpr ⟨hk₂, hk₂K⟩⟩⟩
  · have hright : R.left + (R.right - R.left - 1) + k₂ = R.right + k₂ - 1 := by omega
    simpa only [pinnedSet, hg, hright, ← hpin] using heq

noncomputable def pinnedUnitCandidates (S : Finset PrimeRegion) (K : ℕ) : Finset ℕ := by
  classical
  exact (S.product ((Icc 1 K).product (Icc 1 K))).image
    (fun z => product (Icc (z.1.left - z.2.1 + 1) z.1.left ∪ Icc z.1.right (z.1.right + z.2.2 - 1)))

theorem pinnedUnitCandidates_card (S : Finset PrimeRegion) (K : ℕ) :
    (pinnedUnitCandidates S K).card ≤ S.card * K ^ 2 := by
  classical
  have hc : (S.product ((Icc 1 K).product (Icc 1 K))).card = S.card * K ^ 2 := by
    simp only [finset_product_card, Nat.card_Icc, Nat.add_sub_cancel, pow_two]
  exact card_image_le.trans hc.le

/-- The paper's large-region `m = 1` candidate count. -/
theorem large_pinned_unit_budget (P : SweepParameters) (N T K : ℕ) :
    (pinnedUnitCandidates (largePermanentRegions P N T) K).card * T ≤ N * K ^ 2 := by
  have hc := Nat.mul_le_mul_right T (pinnedUnitCandidates_card (largePermanentRegions P N T) K)
  have hb := Nat.mul_le_mul_right (K ^ 2) (largePermanentRegions_budget P N T)
  nlinarith

/-- For a finite family of prescribed lower products, at most one upper start
is possible for each positive upper length. -/
theorem upper_interval_solutions_count {ι : Type*} (S : Finset ι) (value : ι → ℕ) (N K : ℕ) :
    (((Icc 1 N).product (Icc 1 K)).filter
      (fun cm => ∃ i ∈ S, product (Icc cm.1 (cm.1 + cm.2 - 1)) = value i)).card ≤ S.card * K := by
  classical
  let A := ((Icc 1 N).product (Icc 1 K)).filter
    (fun cm => ∃ i ∈ S, product (Icc cm.1 (cm.1 + cm.2 - 1)) = value i)
  let pick : (cm : ℕ × ℕ) → cm ∈ A → ι := fun cm hcm => ((mem_filter.mp hcm).2).choose
  have hpick : ∀ cm (hcm : cm ∈ A), pick cm hcm ∈ S ∧
      product (Icc cm.1 (cm.1 + cm.2 - 1)) = value (pick cm hcm) :=
    fun cm hcm => ((mem_filter.mp hcm).2).choose_spec
  let f : A → S.product (Icc 1 K) := fun cm =>
    ⟨(pick cm.val cm.property, cm.val.2), mem_product.mpr
      ⟨(hpick cm.val cm.property).1, (mem_product.mp (mem_filter.mp cm.property).1).2⟩⟩
  have hf : Function.Injective f := by
    intro cm dn heq
    have hparams := congrArg Subtype.val heq
    change (pick cm.val cm.property, cm.val.2) = (pick dn.val dn.property, dn.val.2) at hparams
    obtain ⟨hi, hlength⟩ := Prod.mk.inj hparams
    have hc := (mem_Icc.mp (mem_product.mp (mem_filter.mp cm.property).1).1).1
    have hd := (mem_Icc.mp (mem_product.mp (mem_filter.mp dn.property).1).1).1
    have hm := (mem_Icc.mp (mem_product.mp (mem_filter.mp cm.property).1).2).1
    have hv : product (Icc cm.val.1 (cm.val.1 + cm.val.2 - 1)) =
        product (Icc dn.val.1 (dn.val.1 + dn.val.2 - 1)) :=
      (hpick cm.val cm.property).2.trans ((congrArg value hi).trans (hpick dn.val dn.property).2.symm)
    have hstarts : cm.val.1 = dn.val.1 := interval_product_start_unique hc hd hm
      (by simpa only [hlength] using hv)
    exact Subtype.ext (Prod.ext hstarts hlength)
  have hcard : A.card ≤ (S.product (Icc 1 K)).card := card_le_card_of_injective hf
  have hprod := Finset.card_product S (Icc 1 K)
  have hprod' : (S.product (Icc 1 K)).card = S.card * K := by
    change (S ×ˢ Icc 1 K).card = _
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hprod
  exact hcard.trans hprod'.le

noncomputable def pinnedIntervalCandidates (S : Finset PrimeRegion) (N K : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 N).product (Icc 1 K)).filter (fun cm =>
    ∃ z ∈ S.product ((Icc 1 K).product (Icc 1 K)),
      product (Icc cm.1 (cm.1 + cm.2 - 1)) =
        product (Icc (z.1.left - z.2.1 + 1) z.1.left ∪ Icc z.1.right (z.1.right + z.2.2 - 1)))

/-- Counting upper intervals over fixed permanent regions costs one further
length parameter, rather than a curve-point estimate. -/
theorem pinnedIntervalCandidates_card (S : Finset PrimeRegion) (N K : ℕ) :
    (pinnedIntervalCandidates S N K).card ≤ S.card * K ^ 3 := by
  classical
  have h := upper_interval_solutions_count (S.product ((Icc 1 K).product (Icc 1 K)))
    (fun z => product (Icc (z.1.left - z.2.1 + 1) z.1.left ∪ Icc z.1.right (z.1.right + z.2.2 - 1))) N K
  have hb : (pinnedIntervalCandidates S N K).card ≤
      (S.product ((Icc 1 K).product (Icc 1 K))).card * K := by
    convert h using 1
    congr 1
    ext cm
    simp only [pinnedIntervalCandidates, mem_filter]
  simp only [finset_product_card, Nat.card_Icc, Nat.add_sub_cancel] at hb
  nlinarith

/-- The paper's large-region `m ≥ 2` candidate budget (also valid for `m = 1`). -/
theorem large_pinned_interval_budget (P : SweepParameters) (N T K : ℕ) :
    (pinnedIntervalCandidates (largePermanentRegions P N T) N K).card * T ≤ N * K ^ 3 := by
  have hc := Nat.mul_le_mul_right T (pinnedIntervalCandidates_card (largePermanentRegions P N T) N K)
  have hb := Nat.mul_le_mul_right (K ^ 3) (largePermanentRegions_budget P N T)
  nlinarith


end Erdos421
