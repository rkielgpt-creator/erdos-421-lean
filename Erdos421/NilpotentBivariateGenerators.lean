module

public import Erdos421.NilpotentPolynomialLifting
public import Mathlib.Algebra.Polynomial.Bivariate


@[expose] public section

/-! Bivariate local generators over nilpotent coefficient rings. A single
nonzero coefficient on the vertical residue line controls the number of
vertical powers needed, even when the original vertical degree is larger. -/

namespace Erdos421
noncomputable section
open Polynomial Finset

theorem nilpotent_principal_ideal {R : Type*} [CommRing R] (x : R)
    (hx : IsNilpotent x) : IsNilpotent (Ideal.span ({x} : Set R)) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [Ideal.span_singleton_pow, hn]
  exact Ideal.span_singleton_eq_bot.mpr rfl

theorem nilpotent_pair_ideal {R : Type*} [CommRing R] (x y : R)
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    IsNilpotent (Ideal.span ({x, y} : Set R)) := by
  rw [Ideal.span_insert]
  exact (Commute.all _ _).isNilpotent_add
    (nilpotent_principal_ideal x hx) (nilpotent_principal_ideal y hy)

theorem aeval_mem_ideal_of_constant {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Polynomial R) (x : S) (I : Ideal S)
    (hx : x ∈ I) (hP : algebraMap R S (P.coeff 0) ∈ I) : aeval x P ∈ I := by
  conv_rhs => rw [← X_mul_divX_add P]
  rw [map_add, map_mul, aeval_X, aeval_C]
  exact I.add_mem (I.mul_mem_right _ hx) hP

theorem aeval_unit_of_nilpotent {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Polynomial R) (x : S) (hx : IsNilpotent x)
    (hP : IsUnit (P.coeff 0)) : IsUnit (aeval x P) := by
  apply isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub (b := 0)
  · simpa only [aeval_def, eval₂_at_zero] using hP.map (algebraMap R S)
  · simpa only [sub_zero] using hx

theorem nilpotent_adjoin_expansion {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (x : S) (N : ℕ) (hx : x ^ N = 0)
    (c : Algebra.adjoin R ({x} : Set S)) :
    ∃ a : Fin N → R, ∑ u, a u • x ^ u.val = (c : S) := by
  have hc : c.val ∈ (aeval x : Polynomial R →ₐ[R] S).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.property
  obtain ⟨P, hP⟩ := hc
  obtain ⟨a, ha⟩ := nilpotent_aeval_expansion (0 : Ideal R) IsNilpotent.zero
    ((X : Polynomial R) ^ N) x ⟨N, hx⟩ N
    (by intro j hj; simp [coeff_X_pow, ne_of_lt hj, ne_of_gt hj])
    (by simp) (by simpa using hx) P
  exact ⟨a, ha.trans hP⟩

theorem nilpotent_bivariate_expansion {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (F G : Polynomial (Polynomial R)) (p : R) (hp : IsNilpotent p)
    (x y : S) (N μ : ℕ) (hx : x ^ N = 0) (hy : IsNilpotent y)
    (hlow : ∀ j < μ, p ∣ (F.coeff j).coeff 0)
    (hunit : IsUnit ((F.coeff μ).coeff 0))
    (hroot : aevalTower (aeval x) y F = 0) :
    ∃ a : (Fin μ × Fin N) → R,
      ∑ uv, a uv • (x ^ uv.2.val * y ^ uv.1.val) = aevalTower (aeval x) y G := by
  classical
  let B := Algebra.adjoin R ({x} : Set S)
  let xB : B := ⟨x, Algebra.self_mem_adjoin_singleton R x⟩
  let e : Polynomial R →+* B := (aeval xB).toRingHom
  let I : Ideal B := Ideal.span ({algebraMap R B p, xB} : Set B)
  have hxB : IsNilpotent xB := ⟨N, Subtype.ext hx⟩
  have hI : IsNilpotent I :=
    nilpotent_pair_ideal _ _ (hp.map (algebraMap R B)) hxB
  have hcomp : (algebraMap B S).comp e = (aeval x).toRingHom := by
    apply RingHom.ext
    intro P
    change ((aeval xB P : B) : S) = aeval x P
    exact (aeval_algHom_apply B.val xB P).symm
  have hEval (P : Polynomial (Polynomial R)) :
      aeval y (P.map e) = aevalTower (aeval x) y P := by
    rw [aeval_def, eval₂_map, hcomp]
    rfl
  have hlowB (j : ℕ) (hj : j < μ) : (F.map e).coeff j ∈ I := by
    rw [coeff_map]
    apply aeval_mem_ideal_of_constant (F.coeff j) xB I
    · exact Ideal.subset_span (by simp)
    · obtain ⟨r, hr⟩ := hlow j hj
      rw [hr, map_mul]
      exact I.mul_mem_right _ (Ideal.subset_span (by simp))
  have hunitB : IsUnit ((F.map e).coeff μ) := by
    rw [coeff_map]
    exact aeval_unit_of_nilpotent (F.coeff μ) xB hxB hunit
  obtain ⟨c, hc⟩ := nilpotent_aeval_expansion I hI (F.map e) y hy μ hlowB hunitB
    (by rw [hEval]; exact hroot) (G.map e)
  have hcoeff (j : Fin μ) : ∃ a : Fin N → R, ∑ u, a u • x ^ u.val = (c j : S) :=
    nilpotent_adjoin_expansion x N hx (c j)
  choose a ha using hcoeff
  refine ⟨fun uv => a uv.1 uv.2, ?_⟩
  rw [Fintype.sum_prod_type, ← hEval G, ← hc]
  apply sum_congr rfl
  intro j _
  calc
    (∑ u : Fin N, a j u • (x ^ u.val * y ^ j.val)) =
        (∑ u : Fin N, a j u • x ^ u.val) * y ^ j.val := by
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      simp only [Algebra.smul_def, mul_assoc]
    _ = (c j : S) * y ^ j.val := by rw [ha j]
    _ = c j • y ^ j.val := rfl

end
end Erdos421
