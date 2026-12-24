module

public import Erdos421.PolynomialForms
public import Erdos421.Localization
public import Mathlib.Data.Nat.Sqrt


@[expose] public section

namespace Erdos421
open Finset

/-- Basic parameter bounds for ordinary intervals whose product is at most `N`. -/
theorem interval_product_parameter_bounds {a k N : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k)
    (hprod : product (Icc a (a + k - 1)) ≤ N) : a ≤ Nat.sqrt N ∧ k ≤ Nat.log 2 N := by
  have hcard : (Icc a (a + k - 1)).card = k := by
    simp only [Nat.card_Icc]
    omega
  have hbase := pow_le_product (fun n (hn : n ∈ Icc a (a + k - 1)) => (mem_Icc.mp hn).1)
  rw [hcard] at hbase
  have hsquare : a ^ 2 ≤ N :=
    (Nat.pow_le_pow_right (by omega : 0 < a) hk).trans (hbase.trans hprod)
  have htwo := pow_le_product (fun n (hn : n ∈ Icc a (a + k - 1)) => ha.trans (mem_Icc.mp hn).1)
  rw [hcard] at htwo
  exact ⟨Nat.le_sqrt'.mpr hsquare, Nat.le_log_of_pow_le (by norm_num) (htwo.trans hprod)⟩

noncomputable def ordinaryUnitValues (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun v => ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧
    product (Icc a (a + k - 1)) = v)

/-- The paper's ordinary `m = 1` count, in an explicit finite form. -/
theorem ordinaryUnitValues_card (N : ℕ) :
    (ordinaryUnitValues N).card ≤ Nat.sqrt N * Nat.log 2 N := by
  classical
  let S := (Icc 1 (Nat.sqrt N)).product (Icc 1 (Nat.log 2 N))
  let value := fun ak : ℕ × ℕ => product (Icc ak.1 (ak.1 + ak.2 - 1))
  have hsub : ordinaryUnitValues N ⊆ S.image value := by
    intro v hv
    obtain ⟨hvI, a, k, ha, hk, heq⟩ := mem_filter.mp hv
    have hb := interval_product_parameter_bounds ha hk (heq.symm ▸ (mem_Icc.mp hvI).2)
    apply mem_image.mpr
    exact ⟨(a, k), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hb.1⟩,
      mem_Icc.mpr ⟨by omega, hb.2⟩⟩, heq⟩
  have hcard : S.card = Nat.sqrt N * Nat.log 2 N := by
    dsimp only [S]
    have h := Finset.card_product (Icc 1 (Nat.sqrt N)) (Icc 1 (Nat.log 2 N))
    change ((Icc 1 (Nat.sqrt N)) ×ˢ (Icc 1 (Nat.log 2 N))).card = _
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h
  exact (card_le_card hsub).trans (card_image_le.trans hcard.le)

theorem ordinary_unit_certificate_mem {B : Finset ℕ} {d N : ℕ}
    (hinterval : OrdinaryInterval B) (hpos : ∀ n ∈ B, 2 ≤ n)
    (hbelow : ∀ n ∈ B, n < d) (heq : product B = d) (hdN : d ≤ N) :
    d ∈ ordinaryUnitValues N := by
  classical
  obtain ⟨a, b, hab, hB⟩ := hinterval
  have haB : a ∈ B := by rw [hB]; exact mem_Icc.mpr ⟨le_refl _, hab⟩
  have ha : 2 ≤ a := hpos a haB
  have hdpos : 1 ≤ d := by have := hbelow a haB; omega
  have hnonempty : B.Nonempty := ⟨a, haB⟩
  have hsurp := surplus_sign hnonempty (singleton_nonempty d)
    (by intro n hn m hm; have hmd := mem_singleton.mp hm; subst m; exact hbelow n hn)
    (by simpa [product] using heq)
  have hk : 2 ≤ b + 1 - a := by
    rw [hB, Nat.card_Icc, card_singleton] at hsurp
    omega
  have hlen : a + (b + 1 - a) - 1 = b := by omega
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨hdpos, hdN⟩, a, b + 1 - a, ha, hk, ?_⟩
  simpa only [hlen, ← hB] using heq

/-- The two prime endpoints alone bound the left pin when the upper product has
one factor. This is the `sqrt N` pin bound used for small crossed regions. -/
theorem unit_pinned_left_sqrt {B : Finset ℕ} {R : PrimeRegion} {d N : ℕ}
    (hpos : ∀ n ∈ B, 1 ≤ n) (hl : R.left ∈ B) (hr : R.right ∈ B)
    (heq : product B = d) (hdN : d ≤ N) : R.left ≤ Nat.sqrt N := by
  have hsub : {R.left, R.right} ⊆ B := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl <;> assumption
  have hprod : product {R.left, R.right} ≤ product B := by
    unfold product
    exact prod_le_prod_of_subset_of_one_le' hsub (fun n hn _ => hpos n hn)
  have hne : R.left ≠ R.right := ne_of_lt R.ordered
  have hmul : R.left * R.right ≤ N := by
    simpa [product, hne] using hprod.trans (heq.symm ▸ hdN)
  apply Nat.le_sqrt.mpr
  exact (Nat.mul_le_mul_left _ R.ordered.le).trans hmul

end Erdos421
