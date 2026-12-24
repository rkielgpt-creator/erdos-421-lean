module

public import Erdos421.BuchstabSieve
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset


@[expose] public section

/-! Cofactor and twice-iterated forms of the exact finite Buchstab identity.
These are the combinatorial identities underlying Jia's equation (18). -/

namespace Erdos421
noncomputable section
open Finset
open scoped Classical

def sieveCofactors (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (A.filter (fun n => p ∣ n)).image (fun n => n / p)

theorem mem_sieveCofactors (A : Finset ℕ) (p m : ℕ) (hp : 0 < p) :
    m ∈ sieveCofactors A p ↔ p * m ∈ A := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨hA, hdiv⟩ := mem_filter.mp hn
    simpa only [Nat.mul_div_cancel' hdiv] using hA
  · intro h
    apply mem_image.mpr
    exact ⟨p * m, mem_filter.mpr ⟨h, dvd_mul_right p m⟩,
      Nat.mul_div_cancel_left m hp⟩

theorem minFac_mul_prime_iff_rough (p m : ℕ) (hp : p.Prime) :
    (p * m).minFac = p ↔ sieveRough m (p : ℝ) := by
  constructor
  · intro h
    apply (sieveRough_iff_prime_factors m (p : ℝ)).mpr
    intro q hq hqm
    have hdiv : q ∣ p * m := dvd_mul_of_dvd_right hqm p
    have hle := Nat.minFac_le_of_dvd hq.two_le hdiv
    rw [h] at hle
    exact_mod_cast hle
  · intro h
    have hmul : sieveRough (p * m) (p : ℝ) := by
      apply (sieveRough_iff_prime_factors (p * m) (p : ℝ)).mpr
      intro q hq hqpm
      rcases hq.dvd_mul.mp hqpm with hqp | hqm
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        simpa only [heq] using (le_refl (p : ℝ))
      · exact (sieveRough_iff_prime_factors m (p : ℝ)).mp h q hq hqm
    have hne : p * m ≠ 1 := by
      intro heq
      exact hp.not_dvd_one (heq ▸ dvd_mul_right p m)
    have hlo : p ≤ (p * m).minFac := by
      exact_mod_cast hmul.resolve_left hne
    exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)) hlo

theorem leastPrimeSlice_eq_cofactor_image (A : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    leastPrimeSlice A p =
      (siftedSet (sieveCofactors A p) (p : ℝ)).image (fun m => p * m) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hA, hmin⟩ := mem_filter.mp hn
    have hdiv : p ∣ n := hmin ▸ Nat.minFac_dvd n
    have heq : p * (n / p) = n := Nat.mul_div_cancel' hdiv
    apply mem_image.mpr
    refine ⟨n / p, mem_filter.mpr ⟨?_, ?_⟩, heq⟩
    · apply (mem_sieveCofactors A p (n / p) hp.pos).mpr
      simpa only [heq] using hA
    · apply (minFac_mul_prime_iff_rough p (n / p) hp).mp
      simpa only [heq] using hmin
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hA, hrough⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_sieveCofactors A p m hp.pos).mp hA,
      (minFac_mul_prime_iff_rough p m hp).mpr hrough⟩

theorem leastPrimeSlice_card (A : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    (leastPrimeSlice A p).card = (siftedSet (sieveCofactors A p) (p : ℝ)).card := by
  rw [leastPrimeSlice_eq_cofactor_image A p hp]
  exact card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)

theorem buchstab_sieve_identity (A : Finset ℕ) (z w : ℝ) (hzw : z ≤ w) :
    (siftedSet A z).card = (siftedSet A w).card +
      ∑ p ∈ sievePrimeRange z w, (siftedSet (sieveCofactors A p) (p : ℝ)).card := by
  rw [buchstab_sieve_identity_slices A z w hzw]
  congr 1
  apply sum_congr rfl
  intro p hp
  exact leastPrimeSlice_card A p ((mem_sievePrimeRange z w p).mp hp).1

theorem sieveCofactors_comp (A : Finset ℕ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    sieveCofactors (sieveCofactors A p) q = sieveCofactors A (p * q) := by
  ext m
  simp only [mem_sieveCofactors _ _ _ hq, mem_sieveCofactors _ _ _ hp,
    mem_sieveCofactors _ _ _ (Nat.mul_pos hp hq), Nat.mul_assoc]

theorem buchstab_sieve_identity_twice (A : Finset ℕ) (z w : ℝ) (hzw : z ≤ w) :
    (siftedSet A w).card +
        (∑ p ∈ sievePrimeRange z w, (siftedSet (sieveCofactors A p) z).card) =
      (siftedSet A z).card +
        ∑ p ∈ sievePrimeRange z w, ∑ q ∈ sievePrimeRange z (p : ℝ),
          (siftedSet (sieveCofactors A (p * q)) (q : ℝ)).card := by
  have hs : (∑ p ∈ sievePrimeRange z w, (siftedSet (sieveCofactors A p) z).card) =
      (∑ p ∈ sievePrimeRange z w, (siftedSet (sieveCofactors A p) (p : ℝ)).card) +
        ∑ p ∈ sievePrimeRange z w, ∑ q ∈ sievePrimeRange z (p : ℝ),
          (siftedSet (sieveCofactors A (p * q)) (q : ℝ)).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hprime, hzp, _⟩ := (mem_sievePrimeRange z w p).mp hp
    rw [buchstab_sieve_identity (sieveCofactors A p) z (p : ℝ) hzp]
    congr 1
    apply sum_congr rfl
    intro q hq
    have hqprime := ((mem_sievePrimeRange z (p : ℝ) q).mp hq).1
    rw [sieveCofactors_comp A p q hprime.pos hqprime.pos]
  have hfirst := buchstab_sieve_identity A z w hzw
  omega

theorem buchstab_sieve_lower_bound_twice (A : Finset ℕ) (z w : ℝ) (hzw : z ≤ w)
    (Q : ℕ → Finset ℕ) (hQ : ∀ p ∈ sievePrimeRange z w, Q p ⊆ sievePrimeRange z (p : ℝ)) :
    ((siftedSet A z).card : ℝ) -
        (∑ p ∈ sievePrimeRange z w, ((siftedSet (sieveCofactors A p) z).card : ℝ)) +
        (∑ p ∈ sievePrimeRange z w, ∑ q ∈ Q p,
          ((siftedSet (sieveCofactors A (p * q)) (q : ℝ)).card : ℝ)) ≤
      ((siftedSet A w).card : ℝ) := by
  have hid := buchstab_sieve_identity_twice A z w hzw
  have hcast : ((siftedSet A w).card : ℝ) +
      (∑ p ∈ sievePrimeRange z w, ((siftedSet (sieveCofactors A p) z).card : ℝ)) =
      ((siftedSet A z).card : ℝ) +
        ∑ p ∈ sievePrimeRange z w, ∑ q ∈ sievePrimeRange z (p : ℝ),
          ((siftedSet (sieveCofactors A (p * q)) (q : ℝ)).card : ℝ) := by
    exact_mod_cast hid
  have hle : (∑ p ∈ sievePrimeRange z w, ∑ q ∈ Q p,
      ((siftedSet (sieveCofactors A (p * q)) (q : ℝ)).card : ℝ)) ≤
      ∑ p ∈ sievePrimeRange z w, ∑ q ∈ sievePrimeRange z (p : ℝ),
        ((siftedSet (sieveCofactors A (p * q)) (q : ℝ)).card : ℝ) := by
    apply sum_le_sum
    intro p hp
    exact sum_le_sum_of_subset_of_nonneg (hQ p hp) (fun q _ _ => Nat.cast_nonneg _)
  linarith

end
end Erdos421
