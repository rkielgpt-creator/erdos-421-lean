module
public import Erdos421.PortCompat

public import Erdos421.PlaneShear
public import Mathlib.Algebra.Polynomial.Roots


@[expose] public section

/-! A nonzero plane polynomial has a direction in which its degree does not
drop. The leading coefficient along the line `(tT,T)` is a nonzero polynomial
in `t`; over an infinite field one can choose a nonvanishing value. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

def slopeTopPolynomial (F : MvPolynomial (Fin 2) K) : Polynomial K :=
  ∑ s ∈ F.support, if s 0 + s 1 = F.totalDegree then
    Polynomial.monomial (s 0) (F.coeff s) else 0

def rayPolynomial (t : K) : MvPolynomial (Fin 2) K →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.C t * Polynomial.X else Polynomial.X)

theorem slopeTopPolynomial_coeff (F : MvPolynomial (Fin 2) K) (s : Fin 2 →₀ ℕ)
    (hs : s ∈ F.support) (hD : s 0 + s 1 = F.totalDegree) :
    (slopeTopPolynomial F).coeff (s 0) = F.coeff s := by
  rw [slopeTopPolynomial, Polynomial.finset_sum_coeff]
  rw [sum_eq_single s]
  · simp [hD]
  · intro q hq hqs
    by_cases hqD : q 0 + q 1 = F.totalDegree
    · have hq0 : q 0 ≠ s 0 := by
        intro h
        apply hqs
        ext i
        fin_cases i
        · exact h
        · change q 1 = s 1
          omega
      simp [hqD, hq0, Polynomial.coeff_monomial_apply]
    · simp [hqD]
  · exact fun h => (h hs).elim

theorem slopeTopPolynomial_ne_zero (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0) :
    slopeTopPolynomial F ≠ 0 := by
  obtain ⟨s, hs, hD⟩ := Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hF) (fun s => s.sum fun _ a => a)
  have hD' : s 0 + s 1 = F.totalDegree := by
    simpa only [totalDegree, plane_exponent_sum] using hD.symm
  intro hz
  have h := slopeTopPolynomial_coeff F s hs hD'
  rw [hz, Polynomial.coeff_zero] at h
  exact (mem_support_iff.mp hs) h.symm

theorem slopeTopPolynomial_natDegree_le (F : MvPolynomial (Fin 2) K) :
    (slopeTopPolynomial F).natDegree ≤ F.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  split_ifs with h
  · exact (Polynomial.natDegree_monomial_le (F.coeff s)).trans (by omega)
  · simp

theorem rayPolynomial_monomial (t a : K) (s : Fin 2 →₀ ℕ) :
    rayPolynomial t (monomial s a) =
      Polynomial.monomial (s 0 + s 1) (a * t ^ s 0) := by
  rw [rayPolynomial, eval₂Hom_monomial, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_two]
    simp only [if_pos rfl, ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [mul_pow, map_mul, map_pow, pow_add]
    ring
  · intro i
    exact pow_zero _

theorem rayPolynomial_coeff_top (t : K) (F : MvPolynomial (Fin 2) K) :
    (rayPolynomial t F).coeff F.totalDegree = (slopeTopPolynomial F).eval t := by
  have hsum : rayPolynomial t F = ∑ s ∈ F.support, rayPolynomial t (monomial s (F.coeff s)) := by
    conv_lhs => rw [as_sum F]
    simp only [map_sum]
  rw [hsum, Polynomial.finset_sum_coeff, slopeTopPolynomial, Polynomial.eval_finset_sum]
  apply sum_congr rfl
  intro s _
  rw [rayPolynomial_monomial, Polynomial.coeff_monomial_apply]
  by_cases h : s 0 + s 1 = F.totalDegree
  · rw [if_pos h.symm, if_pos h, Polynomial.eval_monomial]
  · rw [if_neg (Ne.symm h), if_neg h, Polynomial.eval_zero]

theorem exists_full_degree_direction [Infinite K]
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0) :
    ∃ t : K, (rayPolynomial t F).coeff F.totalDegree ≠ 0 := by
  by_contra h
  push_neg at h
  apply slopeTopPolynomial_ne_zero F hF
  apply Polynomial.funext
  intro t
  rw [← rayPolynomial_coeff_top, h t, Polynomial.eval_zero]

theorem exists_full_degree_direction_of_card
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (hcard : (F.totalDegree : Cardinal) < Cardinal.mk K) :
    ∃ t : K, (rayPolynomial t F).coeff F.totalDegree ≠ 0 := by
  have hdeg : ((slopeTopPolynomial F).natDegree : Cardinal) ≤ F.totalDegree := by
    exact_mod_cast slopeTopPolynomial_natDegree_le F
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card
    (slopeTopPolynomial F) (slopeTopPolynomial_ne_zero F hF)
    (hdeg.trans_lt hcard)
  exact ⟨t, by rwa [rayPolynomial_coeff_top]⟩

end
end Erdos421
