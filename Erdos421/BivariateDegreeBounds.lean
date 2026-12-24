module
public import Erdos421.PortCompat

public import Erdos421.MonicLocalDeterminants
public import Mathlib.Algebra.Polynomial.BigOperators


@[expose] public section

/-! Total-degree bounds in an iterated polynomial ring. Monic division in the
second variable preserves the bound when the equation's total degree is at most
its vertical degree. This is the degree-control step for an intersection norm. -/

namespace Erdos421
noncomputable section
open Polynomial Finset

variable {K : Type*} [Field K]

def BivariateDegreeLE (F : Polynomial (Polynomial K)) (D : ℕ) : Prop :=
  ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ D

theorem polynomial_sum_degree_offset_le {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial K) (n D : ℕ)
    (h : ∀ i ∈ s, P i ≠ 0 → (P i).natDegree + n ≤ D)
    (hs : (∑ i ∈ s, P i) ≠ 0) : (∑ i ∈ s, P i).natDegree + n ≤ D := by
  obtain ⟨i, hi, hPi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hn : n ≤ D := (Nat.le_add_left n (P i).natDegree).trans (h i hi hPi)
  have hdeg : (∑ i ∈ s, P i).natDegree ≤ D - n := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    by_cases hPj : P j = 0
    · simp [hPj]
    · exact Nat.le_sub_of_add_le (h j hj hPj)
  omega

theorem bivariateDegreeLE_mono {F : Polynomial (Polynomial K)} {D E : ℕ}
    (hF : BivariateDegreeLE F D) (hDE : D ≤ E) : BivariateDegreeLE F E :=
  fun j hj => (hF j hj).trans hDE

theorem bivariateDegreeLE_natDegree {F : Polynomial (Polynomial K)} {D : ℕ}
    (hF : BivariateDegreeLE F D) : F.natDegree ≤ D := by
  by_cases hz : F = 0
  · simp [hz]
  · have h := hF F.natDegree (by simpa only [coeff_natDegree, leadingCoeff_ne_zero] using hz)
    omega

theorem bivariateDegreeLE_zero (D : ℕ) : BivariateDegreeLE (0 : Polynomial (Polynomial K)) D := by
  intro j hj
  simp at hj

theorem bivariateDegreeLE_sum {ι : Type*} (s : Finset ι)
    (P : ι → Polynomial (Polynomial K)) (D : ℕ)
    (hP : ∀ i ∈ s, BivariateDegreeLE (P i) D) :
    BivariateDegreeLE (∑ i ∈ s, P i) D := by
  intro j hj
  rw [finset_sum_coeff] at hj ⊢
  exact polynomial_sum_degree_offset_le s (fun i => (P i).coeff j) j D
    (fun i hi => hP i hi j) hj

theorem bivariateDegreeLE_monomial (i j : ℕ) (a : K) :
    BivariateDegreeLE (monomial j (monomial i a)) (i + j) := by
  intro k hk
  by_cases hjk : j = k
  · subst k
    simpa only [coeff_monomial_same] using
      Nat.add_le_add_right (natDegree_monomial_le (m := i) a) j
  · simp [coeff_monomial_apply, hjk, Ne.symm hjk] at hk

theorem bivariateDegreeLE_sub {F G : Polynomial (Polynomial K)} {D : ℕ}
    (hF : BivariateDegreeLE F D) (hG : BivariateDegreeLE G D) :
    BivariateDegreeLE (F - G) D := by
  intro j hj
  rw [coeff_sub] at hj ⊢
  by_cases hf : F.coeff j = 0
  · have hg : G.coeff j ≠ 0 := by simpa [hf] using hj
    simpa [hf] using hG j hg
  by_cases hg : G.coeff j = 0
  · simpa [hg] using hF j hf
  have h := natDegree_sub_le (F.coeff j) (G.coeff j)
  have hfj := hF j hf
  have hgj := hG j hg
  omega

theorem bivariateDegreeLE_mul_C_X_pow {F : Polynomial (Polynomial K)} {D : ℕ}
    (hF : BivariateDegreeLE F D) (a : Polynomial K) (r : ℕ) :
    BivariateDegreeLE (F * (C a * X ^ r)) (D + a.natDegree + r) := by
  intro j hj
  rw [← mul_assoc, coeff_mul_X_pow'] at hj ⊢
  split_ifs at hj ⊢ with hr
  · rw [coeff_mul_C] at hj ⊢
    have hf : F.coeff (j - r) ≠ 0 := left_ne_zero_of_mul hj
    have h := hF (j - r) hf
    have hd := natDegree_mul_le (p := F.coeff (j - r)) (q := a)
    omega
  · exact (hj rfl).elim

theorem bivariateDegreeLE_modByMonic (F : Polynomial (Polynomial K))
    (hF : F.Monic) (hdegree : BivariateDegreeLE F F.natDegree) :
    ∀ (P : Polynomial (Polynomial K)) (D : ℕ), BivariateDegreeLE P D →
      BivariateDegreeLE (P %ₘ F) D
  | P, D, hP => by
    classical
    by_cases hbig : F.degree ≤ P.degree ∧ P ≠ 0
    · let Q := P - F * (C P.leadingCoeff * X ^ (P.natDegree - F.natDegree))
      have hwf : Q.degree < P.degree := div_wf_lemma hbig hF
      have hle : F.natDegree ≤ P.natDegree := natDegree_le_natDegree hbig.1
      have hlc : P.leadingCoeff.natDegree + P.natDegree ≤ D :=
        hP P.natDegree (by simpa only [coeff_natDegree, leadingCoeff_ne_zero] using hbig.2)
      have hQ : BivariateDegreeLE Q D := by
        apply bivariateDegreeLE_sub hP
        apply bivariateDegreeLE_mono (bivariateDegreeLE_mul_C_X_pow hdegree P.leadingCoeff _)
        omega
      have hrec := bivariateDegreeLE_modByMonic F hF hdegree Q D hQ
      have hrem : P %ₘ F = Q %ₘ F := by
        apply modByMonic_eq_of_dvd_sub hF
        dsimp [Q]
        rw [sub_sub_cancel]
        exact dvd_mul_right F _
      rw [hrem]
      exact hrec
    · by_cases hp : P = 0
      · simpa [hp] using bivariateDegreeLE_zero (K := K) D
      · have hlt : P.degree < F.degree := lt_of_not_ge (fun h => hbig ⟨h, hp⟩)
        rw [(modByMonic_eq_self_iff hF).mpr hlt]
        exact hP
  termination_by P => P

end
end Erdos421
