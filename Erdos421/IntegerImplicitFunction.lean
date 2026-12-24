module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Identities
public import Lean.Elab.Tactic.Omega


@[expose] public section

/-! A finite-order implicit function at an integer residue class with invertible
vertical derivative. One integer polynomial works simultaneously for all the
points of the curve in that residue class, modulo any prescribed power. -/

namespace Erdos421
noncomputable section
open Polynomial

theorem integer_polynomial_eval_congruence (F : Polynomial ℤ) (p x y : ℤ)
    (h : p ∣ x - y) : p ∣ F.eval x - F.eval y := by
  obtain ⟨z, hz⟩ := F.evalSubFactor x y
  rw [hz]
  exact dvd_mul_of_dvd_right h z

theorem bivariate_eval_congruence (F : Polynomial (Polynomial ℤ))
    (p x y a b : ℤ) (hx : p ∣ x - a) (hy : p ∣ y - b) :
    p ∣ F.evalEval x y - F.evalEval a b := by
  have h₁ := integer_polynomial_eval_congruence (F.eval (C y)) p x a hx
  have h₂ := integer_polynomial_eval_congruence (F.map (evalRingHom a)) p y b hy
  rw [map_evalRingHom_eval, map_evalRingHom_eval] at h₂
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

theorem bivariate_substitution_eval (F : Polynomial (Polynomial ℤ))
    (g : Polynomial ℤ) (x : ℤ) : (F.eval g).eval x = F.evalEval x (g.eval x) := by
  simpa only [eval₂_evalRingHom, coe_evalRingHom] using
    (eval₂_at_apply (p := F) (evalRingHom x) g).symm

theorem integer_newton_error_step (F : Polynomial ℤ) (p u y z : ℤ)
    (r : ℕ) (hr : 1 ≤ r) (hy : F.eval y = 0)
    (hder : p ∣ 1 - u * F.derivative.eval z) (happrox : p ^ r ∣ y - z) :
    p ^ (r + 1) ∣ y - (z - u * F.eval z) := by
  obtain ⟨k, hk⟩ := F.binomExpansion z (y - z)
  rw [add_sub_cancel, hy] at hk
  have hlin : p ^ (r + 1) ∣ (1 - u * F.derivative.eval z) * (y - z) := by
    simpa only [pow_succ, mul_comm] using mul_dvd_mul hder happrox
  have hsq : p ^ (r + 1) ∣ (y - z) ^ 2 := by
    apply (pow_dvd_pow p (show r + 1 ≤ r * 2 by omega)).trans
    simpa only [pow_mul] using pow_dvd_pow_of_dvd happrox 2
  have heq : y - (z - u * F.eval z) =
      (1 - u * F.derivative.eval z) * (y - z) - (u * k) * (y - z) ^ 2 := by
    linear_combination -u * hk
  rw [heq]
  exact dvd_sub hlin (dvd_mul_of_dvd_right hsq _)

theorem integer_implicit_polynomial_successor {ι : Type*}
    (F : Polynomial (Polynomial ℤ)) (p a b u : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, p ∣ x i - a) (hy : ∀ i, p ∣ y i - b)
    (hF : ∀ i, F.evalEval (x i) (y i) = 0)
    (hu : p ∣ 1 - u * F.derivative.evalEval a b) :
    ∀ n : ℕ, ∃ g : Polynomial ℤ, ∀ i, p ^ (n + 1) ∣ y i - g.eval (x i) := by
  intro n
  induction n with
  | zero =>
    exact ⟨C b, fun i => by simpa using hy i⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g - C u * F.eval g, ?_⟩
    intro i
    have hpow : p ∣ p ^ (n + 1) := by
      simpa using pow_dvd_pow p (show 1 ≤ n + 1 by omega)
    have hgy : p ∣ y i - g.eval (x i) := hpow.trans (hg i)
    have hgb : p ∣ g.eval (x i) - b := by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub (hy i) hgy
    have hdc := bivariate_eval_congruence F.derivative p (x i) (g.eval (x i)) a b
      (hx i) hgb
    have hd : p ∣ 1 - u * F.derivative.evalEval (x i) (g.eval (x i)) := by
      have h := dvd_sub hu (dvd_mul_of_dvd_right hdc u)
      convert h using 1
      ring
    have hstep := integer_newton_error_step (F.map (evalRingHom (x i))) p u
      (y i) (g.eval (x i)) (n + 1) (by omega)
      (by simpa only [map_evalRingHom_eval] using hF i)
      (by simpa only [derivative_map, map_evalRingHom_eval] using hd) (hg i)
    simpa only [eval_sub, eval_mul, eval_C, bivariate_substitution_eval,
      map_evalRingHom_eval, Nat.succ_eq_add_one] using hstep

theorem integer_implicit_polynomial {ι : Type*}
    (F : Polynomial (Polynomial ℤ)) (p a b u : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, p ∣ x i - a) (hy : ∀ i, p ∣ y i - b)
    (hF : ∀ i, F.evalEval (x i) (y i) = 0)
    (hu : p ∣ 1 - u * F.derivative.evalEval a b) (E : ℕ) :
    ∃ g : Polynomial ℤ, ∀ i, p ^ E ∣ y i - g.eval (x i) := by
  cases E with
  | zero => exact ⟨0, fun i => by simp⟩
  | succ n => exact integer_implicit_polynomial_successor F p a b u x y hx hy hF hu n

end
end Erdos421
