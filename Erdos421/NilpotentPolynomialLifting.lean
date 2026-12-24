module

public import Mathlib.RingTheory.Polynomial.Nilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination


@[expose] public section

/-! Finite nilpotent lifting for local curve generators. If a polynomial
has first nonzero coefficient in degree μ modulo a nilpotent coefficient ideal,
and that coefficient is a unit, a nilpotent root generates an algebra spanned
by its first μ powers. This is a finite algebraic version of local division. -/

namespace Erdos421
noncomputable section
open Polynomial Finset

theorem submodule_top_of_nilpotent_lift {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) (hI : IsNilpotent I)
    (L : Submodule R M) (hL : (⊤ : Submodule R M) ≤ L ⊔ I • ⊤) : L = ⊤ := by
  have hpow (n : ℕ) : (⊤ : Submodule R M) ≤ L ⊔ (I ^ n) • ⊤ := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply hL.trans
      apply (sup_le_sup_left (Submodule.smul_mono le_rfl ih) L).trans
      rw [Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ']
      exact sup_le le_sup_left
        (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)
  obtain ⟨n, hn⟩ := hI
  have h := hpow n
  simpa [hn] using (h.antisymm le_top).symm

theorem nilpotent_root_order_power {R : Type*} [CommRing R]
    (F : Polynomial R) (y : R) (hy : IsNilpotent y) (μ : ℕ)
    (hlow : ∀ j < μ, F.coeff j = 0) (hunit : IsUnit (F.coeff μ))
    (hroot : F.eval y = 0) : y ^ μ = 0 := by
  obtain ⟨Q, hF⟩ := (X_pow_dvd_iff.mpr hlow : (X : Polynomial R) ^ μ ∣ F)
  have hcoeff : Q.coeff 0 = F.coeff μ := by
    rw [hF]
    simpa using (coeff_X_pow_mul Q μ 0).symm
  have hu : IsUnit (Q.eval y) := by
    have h : IsUnit (aeval y Q) :=
      isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub (b := 0)
        (by simpa only [coe_aeval_eq_eval, ← coeff_zero_eq_eval_zero, hcoeff] using hunit)
        (by simpa using hy)
    simpa using h
  rw [hF, eval_mul, eval_pow, eval_X] at hroot
  exact (hu.mul_left_eq_zero).mp hroot

theorem nilpotent_root_order_mod_ideal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (F : Polynomial R) (y : S) (hy : IsNilpotent y)
    (μ : ℕ) (hlow : ∀ j < μ, F.coeff j ∈ I) (hunit : IsUnit (F.coeff μ))
    (hroot : aeval y F = 0) :
    y ^ μ ∈ I.map (algebraMap R S) := by
  let J := I.map (algebraMap R S)
  let q := Ideal.Quotient.mk J
  let f := q.comp (algebraMap R S)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow]
  apply nilpotent_root_order_power (F.map f) (q y) (hy.map q) μ
  · intro j hj
    rw [coeff_map]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ (hlow j hj)
  · rw [coeff_map]
    exact hunit.map f
  · rw [eval_map, ← hom_eval₂]
    simp only [← aeval_def, hroot, map_zero]

theorem nilpotent_root_span {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (hI : IsNilpotent I)
    (F : Polynomial R) (y : S) (hy : IsNilpotent y) (μ : ℕ)
    (hlow : ∀ j < μ, F.coeff j ∈ I) (hunit : IsUnit (F.coeff μ))
    (hroot : aeval y F = 0) (hgen : ∀ s : S, ∃ G : Polynomial R, aeval y G = s) :
    Submodule.span R (Set.range (fun j : Fin μ => y ^ j.val)) = ⊤ := by
  classical
  let L := Submodule.span R (Set.range (fun j : Fin μ => y ^ j.val))
  let J := I.map (algebraMap R S)
  have hpow : y ^ μ ∈ J := nilpotent_root_order_mod_ideal I F y hy μ hlow hunit hroot
  apply submodule_top_of_nilpotent_lift I hI L
  intro s _
  obtain ⟨G, rfl⟩ := hgen s
  have hterm (j : ℕ) : y ^ j ∈ L ⊔ I • (⊤ : Submodule R S) := by
    by_cases hj : j < μ
    · exact (show L ≤ L ⊔ I • ⊤ from le_sup_left)
        (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · apply (show I • (⊤ : Submodule R S) ≤ L ⊔ I • ⊤ from le_sup_right)
      rw [Ideal.smul_top_eq_map]
      change y ^ j ∈ J
      have hle : μ ≤ j := Nat.le_of_not_gt hj
      rw [← Nat.sub_add_cancel hle, pow_add]
      exact J.mul_mem_left _ hpow
  rw [aeval_def, eval₂_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  simpa only [Algebra.smul_def] using (L ⊔ I • (⊤ : Submodule R S)).smul_mem
    (G.coeff j) (hterm j)

theorem nilpotent_root_expansion {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (hI : IsNilpotent I)
    (F : Polynomial R) (y : S) (hy : IsNilpotent y) (μ : ℕ)
    (hlow : ∀ j < μ, F.coeff j ∈ I) (hunit : IsUnit (F.coeff μ))
    (hroot : aeval y F = 0) (hgen : ∀ s : S, ∃ G : Polynomial R, aeval y G = s)
    (s : S) : ∃ c : Fin μ → R, ∑ j, c j • y ^ j.val = s := by
  apply (Submodule.mem_span_range_iff_exists_fun R).mp
  rw [nilpotent_root_span I hI F y hy μ hlow hunit hroot hgen]
  exact Submodule.mem_top

theorem nilpotent_aeval_expansion {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (hI : IsNilpotent I)
    (F : Polynomial R) (y : S) (hy : IsNilpotent y) (μ : ℕ)
    (hlow : ∀ j < μ, F.coeff j ∈ I) (hunit : IsUnit (F.coeff μ))
    (hroot : aeval y F = 0) (G : Polynomial R) :
    ∃ c : Fin μ → R, ∑ j, c j • y ^ j.val = aeval y G := by
  let A := Algebra.adjoin R ({y} : Set S)
  let yA : A := ⟨y, Algebra.self_mem_adjoin_singleton R y⟩
  have hyA : IsNilpotent yA := by
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, Subtype.ext hn⟩
  have hrootA : aeval yA F = 0 := by
    apply Subtype.val_injective
    change A.val (aeval yA F) = A.val 0
    rw [← aeval_algHom_apply, map_zero]
    exact hroot
  have hgen : ∀ a : A, ∃ P : Polynomial R, aeval yA P = a := by
    intro a
    have ha : a.val ∈ (aeval y : Polynomial R →ₐ[R] S).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.property
    obtain ⟨P, hP⟩ := ha
    refine ⟨P, Subtype.ext ?_⟩
    change A.val (aeval yA P) = a.val
    rw [← aeval_algHom_apply]
    exact hP
  obtain ⟨c, hc⟩ := nilpotent_root_expansion I hI F yA hyA μ hlow hunit hrootA hgen
    (aeval yA G)
  refine ⟨c, ?_⟩
  have h := congrArg A.val hc
  have hyAy : A.val yA = y := rfl
  simpa only [map_sum, map_smul, map_pow, ← aeval_algHom_apply, hyAy] using h

end
end Erdos421
