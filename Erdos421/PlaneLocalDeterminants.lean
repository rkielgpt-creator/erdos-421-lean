module

public import Erdos421.PrimePowerLocalDeterminants
public import Erdos421.StandardMonomialAuxiliary
public import Mathlib.Tactic.FinCases


@[expose] public section

/-! Local determinant and auxiliary-polynomial theorems for actual integer
plane curves, in the same multivariate representation as the global counting
problem. All local divisibility hypotheses are proved from the curve equation
and the stated residue conditions. -/

namespace Erdos421
noncomputable section

def planeAsBivariate {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial (Polynomial R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

theorem planeAsBivariate_eval {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (x : Fin 2 → R) :
    (planeAsBivariate F).evalEval (x 0) (x 1) = MvPolynomial.eval x F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeAsBivariate, Polynomial.evalEval_C]
  | add F G hF hG => simp only [map_add, Polynomial.evalEval_add, hF, hG]
  | mul_X F i hF =>
    rw [map_mul, Polynomial.evalEval_mul, hF, map_mul, MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp [planeAsBivariate, Polynomial.evalEval_C, Polynomial.evalEval_X]

theorem planeAsBivariate_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F : MvPolynomial (Fin 2) R) :
    planeAsBivariate (MvPolynomial.map f F) =
      (planeAsBivariate F).map (Polynomial.mapRingHom f) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [planeAsBivariate]
  | add F G hF hG => simp only [map_add, hF, hG, Polynomial.map_add]
  | mul_X F i hF =>
    simp only [map_mul, hF, Polynomial.map_mul]
    congr 1
    fin_cases i <;> simp [planeAsBivariate]

theorem plane_mod_ne_zero_of_constant_leading (F : MvPolynomial (Fin 2) ℤ)
    (c : ℤ) (hlead : (planeAsBivariate F).leadingCoeff = Polynomial.C c)
    (p : ℕ) (hc : ¬(p : ℤ) ∣ c) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0 := by
  intro hzero
  have h := congrArg (fun P : MvPolynomial (Fin 2) (ZMod p) =>
    (planeAsBivariate P).coeff (planeAsBivariate F).natDegree) hzero
  rw [planeAsBivariate_map] at h
  simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, hlead,
    Polynomial.coe_mapRingHom, Polynomial.map_C, map_zero, Polynomial.coeff_zero] at h
  apply hc
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp
  exact Polynomial.C_injective (by simpa only [Polynomial.C_0, Int.coe_castRingHom] using h)

theorem plane_local_determinant_at_nonsingular_residue {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (p : ℕ) (hp : p.Prime) (a : Fin 2 → ℤ) (x : ι → Fin 2 → ℤ)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j)
    (hroot : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hsmooth : ¬(p : ℤ) ∣ (planeAsBivariate F).derivative.evalEval (a 0) (a 1)) :
    (p : ℤ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣
      Matrix.det (fun i j => MvPolynomial.eval (x i) (G j)) := by
  have h := local_curve_determinant_at_nonsingular_residue
    (planeAsBivariate F) (fun j => planeAsBivariate (G j)) p hp (a 0) (a 1)
    (fun i => x i 0) (fun i => x i 1) (fun i => hx i 0) (fun i => hx i 1)
    (fun i => by rw [planeAsBivariate_eval, hroot i]) hsmooth
  simpa only [planeAsBivariate_eval] using h

theorem plane_local_determinant_at_unit_leading_residue {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F : MvPolynomial (Fin 2) ℤ) (c : ℤ)
    (hF : (planeAsBivariate F).leadingCoeff = Polynomial.C c)
    (hdeg : 0 < (planeAsBivariate F).natDegree)
    (G : ι → MvPolynomial (Fin 2) ℤ)
    (p : ℕ) (hp : p.Prime) (hc : ¬(p : ℤ) ∣ c)
    (a : Fin 2 → ℤ) (x : ι → Fin 2 → ℤ)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j)
    (hroot : ∀ i, MvPolynomial.eval (x i) F = 0)
    (E : ℕ) (hE : 2 * (planeAsBivariate F).natDegree * E +
      3 * (planeAsBivariate F).natDegree * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => MvPolynomial.eval (x i) (G j)) := by
  have h := local_curve_determinant_at_unit_leading_residue
    (planeAsBivariate F) c hF hdeg (fun j => planeAsBivariate (G j))
    p hp hc (a 0) (a 1) (fun i => x i 0) (fun i => x i 1)
    (fun i => hx i 0) (fun i => hx i 1)
    (fun i => by rw [planeAsBivariate_eval, hroot i]) E hE
  simpa only [planeAsBivariate_eval] using h

theorem plane_auxiliary_at_nonsingular_residue {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0)
    (m : MonomialOrder (Fin 2)) (e : ι → Fin 2 →₀ ℕ) (he : Function.Injective e)
    (hstandard : ∀ j, ¬m.degree (MvPolynomial.map (Int.castRingHom ℚ) F) ≤ e j)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (p : ℕ) (hp : p.Prime) (a : Fin 2 → ℤ) (x : κ → Fin 2 → ℤ)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j)
    (hroot : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hsmooth : ¬(p : ℤ) ∣ (planeAsBivariate F).derivative.evalEval (a 0) (a 1))
    (B : ℤ) (hbox : ∀ i j, |x i j| ≤ B)
    (hlarge : (Nat.factorial (Fintype.card ι) : ℤ) *
      B ^ (∑ j, (e j).sum fun _ a => a) <
        (p : ℤ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (∀ i, MvPolynomial.eval (x i) P = 0) ∧
      ¬MvPolynomial.map (Int.castRingHom ℚ) F ∣ MvPolynomial.map (Int.castRingHom ℚ) P := by
  have hFQ : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0 := by
    intro hzero
    exact hF (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa using hzero))
  apply standard_auxiliary_polynomial_of_large_divisors m
    (MvPolynomial.map (Int.castRingHom ℚ) F) hFQ e he hstandard x d hd B hbox
    (fun _ => (p : ℤ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2))
  · intro f
    exact plane_local_determinant_at_nonsingular_residue F
      (fun j => MvPolynomial.monomial (e j) 1) p hp a (fun i => x (f i))
      (fun i j => hx (f i) j) (fun i => hroot (f i)) hsmooth
  · intro f
    simpa only [abs_of_nonneg (pow_nonneg (Int.natCast_nonneg p) _)] using hlarge

theorem plane_auxiliary_at_unit_leading_residue {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) (c : ℤ)
    (hlead : (planeAsBivariate F).leadingCoeff = Polynomial.C c)
    (hdeg : 0 < (planeAsBivariate F).natDegree)
    (m : MonomialOrder (Fin 2)) (e : ι → Fin 2 →₀ ℕ) (he : Function.Injective e)
    (hstandard : ∀ j, ¬m.degree (MvPolynomial.map (Int.castRingHom ℚ) F) ≤ e j)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (p : ℕ) (hp : p.Prime) (hc : ¬(p : ℤ) ∣ c)
    (a : Fin 2 → ℤ) (x : κ → Fin 2 → ℤ)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a j)
    (hroot : ∀ i, MvPolynomial.eval (x i) F = 0)
    (E : ℕ) (hE : 2 * (planeAsBivariate F).natDegree * E +
      3 * (planeAsBivariate F).natDegree * Fintype.card ι ≤ (Fintype.card ι) ^ 2)
    (B : ℤ) (hbox : ∀ i j, |x i j| ≤ B)
    (hlarge : (Nat.factorial (Fintype.card ι) : ℤ) *
      B ^ (∑ j, (e j).sum fun _ a => a) < (p : ℤ) ^ E) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      (∀ i, MvPolynomial.eval (x i) P = 0) ∧
      ¬MvPolynomial.map (Int.castRingHom ℚ) F ∣ MvPolynomial.map (Int.castRingHom ℚ) P := by
  have hFQ : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0 := by
    intro hzero
    exact hF (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa using hzero))
  apply standard_auxiliary_polynomial_of_large_divisors m
    (MvPolynomial.map (Int.castRingHom ℚ) F) hFQ e he hstandard x d hd B hbox
    (fun _ => (p : ℤ) ^ E)
  · intro f
    exact plane_local_determinant_at_unit_leading_residue F c hlead hdeg
      (fun j => MvPolynomial.monomial (e j) 1) p hp hc a (fun i => x (f i))
      (fun i j => hx (f i) j) (fun i => hroot (f i)) E hE
  · intro f
    simpa only [abs_of_nonneg (pow_nonneg (Int.natCast_nonneg p) _)] using hlarge

end
end Erdos421
