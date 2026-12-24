module

public import Erdos421.HilbertWeights
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Div


@[expose] public section

/-! Local determinant estimates by monic polynomial division. No smoothness
hypothesis is imposed. The exponent uses the full vertical degree, not the
local multiplicity occurring in the sharper CCDN estimate. -/

namespace Erdos421
noncomputable section
open Polynomial Finset Matrix

variable {R : Type*} [CommRing R]

theorem bivariate_vertical_taylor_eval (F : Polynomial (Polynomial R)) (b x y : R) :
    (taylor (C b) F).evalEval x (y - b) = F.evalEval x y := by
  change ((taylor (C b) F).eval (C (y - b))).eval x = (F.eval (C y)).eval x
  rw [map_sub, taylor_eval_sub]

theorem bivariate_rectangular_taylor_expansion (F : Polynomial (Polynomial R))
    (a b x y : R) (m D : ℕ) (hm : F.natDegree < m)
    (hD : ∀ v : Fin m, (taylor a ((taylor (C b) F).coeff v.val)).natDegree < D) :
    F.evalEval x y = ∑ v : Fin m, ∑ u : Fin D,
      (taylor a ((taylor (C b) F).coeff v.val)).coeff u.val *
        (x - a) ^ u.val * (y - b) ^ v.val := by
  rw [← bivariate_vertical_taylor_eval F b x y, ← eval₂_evalRingHom,
    eval₂_eq_sum_range' (evalRingHom x) (by simpa using hm), ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro v _
  change ((taylor (C b) F).coeff v.val).eval x * (y - b) ^ v.val = _
  rw [← taylor_eval_sub a ((taylor (C b) F).coeff v.val) x,
    eval_eq_sum_range' (hD v), ← Fin.sum_univ_eq_sum_range, sum_mul]

theorem monic_bivariate_remainder_eval (F G : Polynomial (Polynomial R))
    (hF : F.Monic) (x y : R) (hroot : F.evalEval x y = 0) :
    (G %ₘ F).evalEval x y = G.evalEval x y := by
  simpa only [eval₂_evalRingHom] using
    (eval₂_modByMonic_eq_self_of_root (f := evalRingHom x) (p := G)
      (by simpa only [eval₂_evalRingHom] using hroot))

theorem monic_local_curve_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial R)) (hF : F.Monic) (hdeg : 0 < F.natDegree)
    (G : ι → Polynomial (Polynomial R)) (p a b : R) (x y : ι → R)
    (hx : ∀ i, p ∣ x i - a) (hy : ∀ i, p ∣ y i - b)
    (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) (hE : 2 * F.natDegree * E + 3 * F.natDegree * Fintype.card ι ≤
      (Fintype.card ι) ^ 2) :
    p ^ E ∣ Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  classical
  let m := F.natDegree
  let H : ι → Polynomial (Polynomial R) := fun j => G j %ₘ F
  have hF1 : F ≠ 1 := by intro h; simp [h] at hdeg
  have hH (j : ι) : (H j).natDegree < m := natDegree_modByMonic_lt (G j) hF hF1
  let T (j : ι) (v : Fin m) : Polynomial R := taylor a ((taylor (C b) (H j)).coeff v.val)
  let D := (univ.sup fun j : ι => univ.sup fun v : Fin m => (T j v).natDegree) + 1
  have hD (j : ι) (v : Fin m) : (T j v).natDegree < D := by
    apply Nat.lt_succ_of_le
    exact (le_sup (f := fun v : Fin m => (T j v).natDegree) (mem_univ v)).trans
      (le_sup (f := fun j : ι => univ.sup fun v : Fin m => (T j v).natDegree) (mem_univ j))
  let A : Matrix ι (Fin m × Fin D) R :=
    fun i uv => (x i - a) ^ uv.2.val * (y i - b) ^ uv.1.val
  let B : Matrix (Fin m × Fin D) ι R := fun uv j => (T j uv.1).coeff uv.2.val
  have hAB : A * B = (fun i j => (G j).evalEval (x i) (y i) : Matrix ι ι R) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [← monic_bivariate_remainder_eval F (G j) hF (x i) (y i) (hroot i)]
    rw [bivariate_rectangular_taylor_expansion (H j) a b (x i) (y i) m D (hH j) (hD j)]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    dsimp [A, B, T]
    ring
  rw [← hAB]
  let e : Fin m × Fin D → ℕ × ℕ := fun uv => (uv.2.val, uv.1.val)
  apply standard_plane_generator_divisibility A B p 0 m (by simpa [m] using hdeg) e
  · intro uv wz h
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.snd h)
    · exact Fin.ext (congrArg Prod.fst h)
  · intro uv h
    exact (Nat.not_le_of_lt uv.1.isLt) h.2
  · intro i uv
    dsimp [e, A]
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hx i) _) (pow_dvd_pow_of_dvd (hy i) _)
  · simpa only [zero_add, m] using hE

theorem unit_leading_local_curve_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial R)) (hF : IsUnit F.leadingCoeff) (hdeg : 0 < F.natDegree)
    (G : ι → Polynomial (Polynomial R)) (p a b : R) (x y : ι → R)
    (hx : ∀ i, p ∣ x i - a) (hy : ∀ i, p ∣ y i - b)
    (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) (hE : 2 * F.natDegree * E + 3 * F.natDegree * Fintype.card ι ≤
      (Fintype.card ι) ^ 2) :
    p ^ E ∣ Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  have hmonic := monic_of_isUnit_leadingCoeff_inv_smul hF
  have hdegree : (hF.unit⁻¹ • F).natDegree = F.natDegree :=
    natDegree_smul_of_smul_regular F (isSMulRegular_of_group _)
  apply monic_local_curve_determinant (hF.unit⁻¹ • F) hmonic
    (by simpa only [hdegree] using hdeg) G p a b x y hx hy
  · intro i
    simp only [Units.smul_def, smul_eq_C_mul, evalEval_mul, evalEval_C, hroot i, mul_zero]
  · simpa only [hdegree] using hE

end
end Erdos421
