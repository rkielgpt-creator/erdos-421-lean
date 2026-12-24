module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.ZMod.Basic


@[expose] public section

/-! Elementary archimedean and divisibility steps of the determinant method.
These lemmas do not assume or establish the CCDN point-counting bound. -/

namespace Erdos421
noncomputable section
open Matrix Finset Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinant_column_bound {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    (A : Matrix ι ι R) (abv : AbsoluteValue R S) (w : ι → S)
    (hw : ∀ i j, abv (A i j) ≤ w j) :
    abv A.det ≤ Nat.factorial (Fintype.card ι) • ∏ j, w j := by
  calc
    abv A.det = abv (∑ σ : Perm ι, Perm.sign σ • ∏ i, A (σ i) i) :=
      congrArg abv (det_apply A)
    _ ≤ ∑ σ : Perm ι, abv (Perm.sign σ • ∏ i, A (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Perm ι, ∏ i, abv (A (σ i) i) := by
      apply sum_congr rfl
      intro σ _
      rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Perm ι, ∏ i, w i := by
      apply sum_le_sum
      intro σ _
      exact prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => hw _ _)
    _ = Nat.factorial (Fintype.card ι) • ∏ j, w j := by
      rw [sum_const, card_univ, Fintype.card_perm]

theorem determinant_column_divisibility {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (q : ι → R) (hq : ∀ i j, q j ∣ A i j) :
    (∏ j, q j) ∣ A.det := by
  rw [det_apply']
  apply dvd_sum
  intro σ _
  exact dvd_mul_of_dvd_right
    (prod_dvd_prod_of_dvd _ _ (fun j _ => hq (σ j) j)) _

theorem determinant_congruence (A B : Matrix ι ι ℤ) (D : ℤ)
    (h : ∀ i j, D ∣ A i j - B i j) : D ∣ A.det - B.det := by
  apply Int.natAbs_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D.natAbs).mp
  rw [Int.cast_sub, sub_eq_zero]
  change (Int.castRingHom (ZMod D.natAbs)) A.det =
    (Int.castRingHom (ZMod D.natAbs)) B.det
  rw [RingHom.map_det, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ D.natAbs).mpr
  apply Int.natAbs_dvd.mpr
  simpa only [neg_sub] using dvd_neg.mpr (h i j)

theorem integer_zero_of_large_divisor {a D B : ℤ}
    (hdiv : D ∣ a) (hbound : |a| ≤ B) (hlarge : B < |D|) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  have h : (a.natAbs : ℤ) < (D.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using hbound.trans_lt hlarge
  exact_mod_cast h

theorem determinant_zero_of_large_divisor (A : Matrix ι ι ℤ)
    (w : ι → ℤ) (D : ℤ) (hw : ∀ i j, |A i j| ≤ w j)
    (hdiv : D ∣ A.det)
    (hlarge : (Nat.factorial (Fintype.card ι) : ℤ) * (∏ j, w j) < |D|) :
    A.det = 0 := by
  apply integer_zero_of_large_divisor hdiv _ hlarge
  simpa only [nsmul_eq_mul, AbsoluteValue.abs_apply] using
    determinant_column_bound A AbsoluteValue.abs w hw

theorem determinant_zero_of_coprime_divisors {κ : Type*}
    (A : Matrix ι ι ℤ) (w : ι → ℤ) (s : Finset κ) (q : κ → ℤ)
    (hw : ∀ i j, |A i j| ≤ w j)
    (hcop : (s : Set κ).Pairwise (fun p r => IsCoprime (q p) (q r)))
    (hdiv : ∀ p ∈ s, q p ∣ A.det)
    (hlarge : (Nat.factorial (Fintype.card ι) : ℤ) * (∏ j, w j) < |∏ p ∈ s, q p|) :
    A.det = 0 :=
  determinant_zero_of_large_divisor A w _ hw (prod_dvd_of_coprime hcop hdiv) hlarge

end
end Erdos421
