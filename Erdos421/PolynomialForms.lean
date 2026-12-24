module
public import Erdos421.PortCompat

public import Erdos421.NoLine
public import Erdos421.BlockRegions
public import Erdos421.BinarySurplus


@[expose] public section

namespace Erdos421
open Finset Polynomial

/-- Products of shifted factors indexed from zero. -/
def risingProduct (c m : ℕ) : ℕ := ∏ i ∈ range m, (c + i)

theorem list_range_product {K : Type*} [CommMonoid K] (f : ℕ → K) (m : ℕ) :
    ((List.range m).map f).prod = ∏ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.prod_range_succ, prod_range_succ, ih]

theorem interval_product_rising {c m : ℕ} (hc : 1 ≤ c) :
    product (Icc c (c + m - 1)) = risingProduct c m := by
  have hright : c + m - 1 + 1 = c + m := by omega
  unfold product risingProduct
  rw [← Nat.Ico_succ_right, Nat.succ_eq_add_one, hright, prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel_left]

theorem interval_product_falling {x k : ℕ} (hk : k ≤ x) :
    product (Icc (x - k + 1) x) = ∏ i ∈ range k, (x - i) := by
  have h := prod_Ico_reflect (fun n : ℕ => n) 0 (m := k) (n := x) (by omega)
  have hsub : x + 1 - k = x - k + 1 := by omega
  simpa only [Nat.sub_zero, hsub, Nat.Ico_zero_eq_range, Nat.Ico_succ_right, product] using h.symm

theorem risingProduct_strictMono {m : ℕ} (hm : 0 < m) :
    StrictMonoOn (fun c : ℕ => risingProduct c m) (Set.Ici 1) := by
  intro a ha b hb hab
  change 1 ≤ a at ha
  unfold risingProduct
  apply prod_lt_prod_of_nonempty₀
  · intro i _
    change 0 < a + i
    omega
  · intro i _
    change a + i < b + i
    omega
  · exact nonempty_range_iff.mpr (Nat.ne_of_gt hm)

theorem interval_product_start_unique {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 0 < m)
    (heq : product (Icc a (a + m - 1)) = product (Icc b (b + m - 1))) : a = b := by
  rw [interval_product_rising ha, interval_product_rising hb] at heq
  exact (risingProduct_strictMono hm).injOn ha hb heq

theorem eval_upperOffsets (c m : ℕ) :
    (linearProduct (upperOffsets (K := ℤ) m)).eval (c : ℤ) = (risingProduct c m : ℤ) := by
  rw [eval_linearProduct]
  simp only [upperOffsets, List.map_map, Function.comp_def]
  rw [list_range_product]
  simp only [risingProduct, Nat.cast_prod, Nat.cast_add]

theorem eval_lowerOffsets {x k₁ : ℕ} (hk₁ : k₁ ≤ x) (k₂ g : ℕ) :
    (linearProduct (lowerOffsets (K := ℤ) k₁ k₂ g)).eval (x : ℤ) =
      (product (Icc (x - k₁ + 1) x) : ℤ) * (risingProduct (x + g + 1) k₂ : ℤ) := by
  rw [eval_linearProduct]
  simp only [lowerOffsets, List.map_append, List.prod_append, List.map_map, Function.comp_def]
  rw [list_range_product, list_range_product, interval_product_falling hk₁]
  congr 1
  · rw [Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    have hi' : i ≤ x := (mem_range.mp hi).le.trans hk₁
    rw [Nat.cast_sub hi']
    ring
  · simp only [risingProduct, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    apply prod_congr rfl
    intro i _
    ring

/-- Exact equation for two runs pinned to a deleted region's prime endpoints. -/
theorem pinned_product_polynomial_equation {B : Finset ℕ} {R : PrimeRegion}
    {k₁ k₂ c d : ℕ} (hk₁ : k₁ ≤ R.left) (hc : 1 ≤ c) (hcd : c ≤ d)
    (hB : B = Icc (R.left - k₁ + 1) R.left ∪ Icc R.right (R.right + k₂ - 1))
    (heq : product B = product (Icc c d)) :
    (linearProduct (lowerOffsets (K := ℤ) k₁ k₂ (R.right - R.left - 1))).eval (R.left : ℤ) =
      (linearProduct (upperOffsets (K := ℤ) (d + 1 - c))).eval (c : ℤ) := by
  have hg : R.left + (R.right - R.left - 1) + 1 = R.right := by have := R.ordered; omega
  have hu : c + (d + 1 - c) - 1 = d := by omega
  have hrpos : 1 ≤ R.right := by have := R.ordered; omega
  have hd : Disjoint (Icc (R.left - k₁ + 1) R.left) (Icc R.right (R.right + k₂ - 1)) := by
    apply disjoint_left.mpr
    intro n hn hn'
    have := mem_Icc.mp hn
    have := mem_Icc.mp hn'
    have := R.ordered
    omega
  have hp : product B = product (Icc (R.left - k₁ + 1) R.left) * risingProduct R.right k₂ := by
    rw [hB, product, prod_union hd]
    rw [← product, ← product, interval_product_rising hrpos]
  rw [hp] at heq
  have hupp := interval_product_rising (c := c) (m := d + 1 - c) hc
  rw [hu] at hupp
  rw [hupp] at heq
  rw [eval_lowerOffsets hk₁, hg, eval_upperOffsets]
  exact_mod_cast heq

/-- The ordinary interval case is the same polynomial family with an empty
second run. -/
theorem interval_product_polynomial_equation {x k c d : ℕ} (hk : k ≤ x)
    (hc : 1 ≤ c) (hcd : c ≤ d)
    (heq : product (Icc (x - k + 1) x) = product (Icc c d)) :
    (linearProduct (lowerOffsets (K := ℤ) k 0 0)).eval (x : ℤ) =
      (linearProduct (upperOffsets (K := ℤ) (d + 1 - c))).eval (c : ℤ) := by
  have hu : c + (d + 1 - c) - 1 = d := by omega
  have hupp := interval_product_rising (c := c) (m := d + 1 - c) hc
  rw [hu] at hupp
  rw [hupp] at heq
  rw [eval_lowerOffsets hk, eval_upperOffsets]
  simpa only [risingProduct, range_zero, prod_empty, Nat.cast_one, mul_one] using congrArg (fun n : ℕ => (n : ℤ)) heq

end Erdos421
