module

public import Erdos421.IntegerImplicitFunction
public import Erdos421.LocalDeterminants
public import Mathlib.Algebra.Field.ZMod


@[expose] public section

/-! Local determinant divisibility for actual curve points when the vertical
derivative is invertible modulo the prime. This discharges the generator
condition in that nonsingular case, using finite-order implicit interpolation. -/

namespace Erdos421
noncomputable section
open Polynomial Matrix

theorem local_curve_determinant_of_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial ℤ)) (G : ι → Polynomial (Polynomial ℤ))
    (p a b u : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, p ∣ x i - a) (hy : ∀ i, p ∣ y i - b)
    (hF : ∀ i, F.evalEval (x i) (y i) = 0)
    (hu : p ∣ 1 - u * F.derivative.evalEval a b) :
    p ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣
      Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  let E := Fintype.card ι * (Fintype.card ι - 1) / 2
  obtain ⟨g, hg⟩ := integer_implicit_polynomial F p a b u x y hx hy hF hu E
  let M : Matrix ι ι ℤ := fun i j => (G j).evalEval (x i) (y i)
  let N : Matrix ι ι ℤ := fun i j => ((G j).eval g).eval (x i)
  have hdiff : p ^ E ∣ M.det - N.det := by
    apply determinant_congruence
    intro i j
    have h := integer_polynomial_eval_congruence ((G j).map (evalRingHom (x i)))
      (p ^ E) (y i) (g.eval (x i)) (hg i)
    rw [map_evalRingHom_eval, map_evalRingHom_eval] at h
    change p ^ E ∣ (G j).evalEval (x i) (y i) - ((G j).eval g).eval (x i)
    rw [bivariate_substitution_eval (G j) g (x i)]
    exact h
  have hN : p ^ E ∣ N.det :=
    polynomial_evaluation_local_divisibility_explicit (fun j => (G j).eval g) x p a hx
  exact (sub_add_cancel M.det N.det) ▸ dvd_add hdiff hN

theorem integer_inverse_mod_prime (p : ℕ) (hp : p.Prime) (d : ℤ)
    (hd : ¬(p : ℤ) ∣ d) : ∃ u : ℤ, (p : ℤ) ∣ 1 - u * d := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd' : (d : ZMod p) ≠ 0 := by
    intro h
    exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  refine ⟨((d : ZMod p)⁻¹).val, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hd').symm

theorem local_curve_determinant_at_nonsingular_residue {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial ℤ)) (G : ι → Polynomial (Polynomial ℤ))
    (p : ℕ) (hp : p.Prime) (a b : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, (p : ℤ) ∣ x i - a) (hy : ∀ i, (p : ℤ) ∣ y i - b)
    (hF : ∀ i, F.evalEval (x i) (y i) = 0)
    (hsmooth : ¬(p : ℤ) ∣ F.derivative.evalEval a b) :
    (p : ℤ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣
      Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  obtain ⟨u, hu⟩ := integer_inverse_mod_prime p hp _ hsmooth
  exact local_curve_determinant_of_inverse F G p a b u x y hx hy hF hu

end
end Erdos421
