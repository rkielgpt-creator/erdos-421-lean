module

public import Erdos421.NilpotentBivariateGenerators
public import Erdos421.PrimePowerLocalDeterminants


@[expose] public section

/-! Local determinants governed by the order of the reduced equation on a
vertical line. The coefficient above that order may have arbitrary degree;
there is no global leading-coefficient or smoothness assumption. -/

namespace Erdos421
noncomputable section
open Polynomial Finset Matrix

theorem bivariate_aeval_pi_apply {R ι : Type*} [CommRing R]
    (F : Polynomial (Polynomial R)) (x y : ι → R) (i : ι) :
    (aevalTower (aeval x) y F) i = F.evalEval (x i) (y i) := by
  let q : (ι → R) →+* R := Pi.evalRingHom (fun _ => R) i
  change q (F.eval₂ (aeval x).toRingHom y) = _
  rw [hom_eval₂]
  have hcomp : q.comp (aeval x).toRingHom = evalRingHom (x i) := by
    apply RingHom.ext
    intro P
    exact aeval_pi_apply₂ (p := P) (x := x) i
  rw [hcomp, eval₂_evalRingHom]
  rfl

theorem nilpotent_vertical_order_determinant {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial R)) (G : ι → Polynomial (Polynomial R))
    (p : R) (hp : IsNilpotent p) (x y : ι → R) (hx : ∀ i, p ∣ x i) (hy : ∀ i, p ∣ y i)
    (μ : ℕ) (hμ : 0 < μ) (hlow : ∀ j < μ, p ∣ (F.coeff j).coeff 0)
    (hunit : IsUnit ((F.coeff μ).coeff 0)) (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) (hE : 2 * μ * E + 3 * μ * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    p ^ E ∣ Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  classical
  obtain ⟨N, hN⟩ := hp
  have hxN : x ^ N = 0 := by
    ext i
    have h := pow_dvd_pow_of_dvd (hx i) N
    rwa [hN, zero_dvd_iff] at h
  have hyN : y ^ N = 0 := by
    ext i
    have h := pow_dvd_pow_of_dvd (hy i) N
    rwa [hN, zero_dvd_iff] at h
  have hroot' : aevalTower (aeval x) y F = 0 := by
    ext i
    rw [bivariate_aeval_pi_apply, hroot i]
    rfl
  have hexpand (j : ι) := nilpotent_bivariate_expansion F (G j) p ⟨N, hN⟩
    x y N μ hxN ⟨N, hyN⟩ hlow hunit hroot'
  choose c hc using hexpand
  let A : Matrix ι (Fin μ × Fin N) R := fun i uv => (x i) ^ uv.2.val * (y i) ^ uv.1.val
  let B : Matrix (Fin μ × Fin N) ι R := fun uv j => c j uv
  have hAB : A * B = (fun i j => (G j).evalEval (x i) (y i) : Matrix ι ι R) := by
    ext i j
    rw [Matrix.mul_apply]
    have h := congrFun (hc j) i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul,
      bivariate_aeval_pi_apply] at h
    simpa only [A, B, mul_comm] using h
  rw [← hAB]
  let e : Fin μ × Fin N → ℕ × ℕ := fun uv => (uv.2.val, uv.1.val)
  apply standard_plane_generator_divisibility A B p 0 μ (by simpa using hμ) e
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
  · simpa only [zero_add] using hE

theorem integer_vertical_order_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial ℤ)) (G : ι → Polynomial (Polynomial ℤ))
    (p : ℕ) (hp : p.Prime) (x y : ι → ℤ)
    (hx : ∀ i, (p : ℤ) ∣ x i) (hy : ∀ i, (p : ℤ) ∣ y i)
    (μ : ℕ) (hμ : 0 < μ) (hlow : ∀ j < μ, (p : ℤ) ∣ (F.coeff j).coeff 0)
    (hunit : ¬(p : ℤ) ∣ (F.coeff μ).coeff 0)
    (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) (hE : 2 * μ * E + 3 * μ * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  let f : ℤ →+* ZMod (p ^ E) := Int.castRingHom _
  let g := mapRingHom f
  have hpzero : (f p) ^ E = 0 := by
    rw [map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hlow' (j : ℕ) (hj : j < μ) : f p ∣ ((F.map g).coeff j).coeff 0 := by
    rw [show ((F.map g).coeff j).coeff 0 = f ((F.coeff j).coeff 0) by simp [g, coeff_map]]
    exact f.map_dvd (hlow j hj)
  have hunit' : IsUnit (((F.map g).coeff μ).coeff 0) := by
    rw [show ((F.map g).coeff μ).coeff 0 = f ((F.coeff μ).coeff 0) by simp [g, coeff_map]]
    change IsUnit (((F.coeff μ).coeff 0 : ℤ) : ZMod (p^E))
    exact integer_unit_mod_prime_power p hp ((F.coeff μ).coeff 0) hunit E
  have hdiv := nilpotent_vertical_order_determinant (F.map g) (fun j => (G j).map g)
    (f p) ⟨E, hpzero⟩ (fun i => f (x i)) (fun i => f (y i))
    (fun i => f.map_dvd (hx i)) (fun i => f.map_dvd (hy i)) μ hμ hlow' hunit'
    (fun i => by rw [map_mapRingHom_evalEval, hroot i, map_zero]) E hE
  rw [hpzero, zero_dvd_iff] at hdiv
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ E)).mp
  let M : Matrix ι ι ℤ := fun i j => (G j).evalEval (x i) (y i)
  change f M.det = 0
  rw [f.map_det M]
  convert hdiv using 1
  congr 1
  ext i j
  change f ((G j).evalEval (x i) (y i)) = ((G j).map g).evalEval (f (x i)) (f (y i))
  exact (map_mapRingHom_evalEval f (G j) (x i) (y i)).symm

def bivariateShift {R : Type*} [CommRing R] (F : Polynomial (Polynomial R)) (a b : R) :
    Polynomial (Polynomial R) :=
  (taylor (C b) F).map (taylorAlgHom a).toRingHom

theorem bivariateShift_eval {R : Type*} [CommRing R]
    (F : Polynomial (Polynomial R)) (a b x y : R) :
    (bivariateShift F a b).evalEval (x - a) (y - b) = F.evalEval x y := by
  unfold bivariateShift
  rw [← eval₂_evalRingHom, eval₂_map]
  have hcomp : (evalRingHom (x - a)).comp (taylorAlgHom a).toRingHom = evalRingHom x := by
    apply RingHom.ext
    intro P
    exact taylor_eval_sub a P x
  rw [hcomp, eval₂_evalRingHom, bivariate_vertical_taylor_eval]

theorem bivariateShift_vertical_coeff {R : Type*} [CommRing R]
    (F : Polynomial (Polynomial R)) (a b : R) (j : ℕ) :
    ((bivariateShift F a b).coeff j).coeff 0 = ((taylor (C b) F).coeff j).eval a := by
  rw [bivariateShift, coeff_map]
  exact taylor_coeff_zero _ _

theorem local_curve_determinant_at_vertical_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial ℤ)) (G : ι → Polynomial (Polynomial ℤ))
    (p : ℕ) (hp : p.Prime) (a b : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, (p : ℤ) ∣ x i - a) (hy : ∀ i, (p : ℤ) ∣ y i - b)
    (μ : ℕ) (hμ : 0 < μ)
    (hlow : ∀ j < μ, (p : ℤ) ∣ ((taylor (C b) F).coeff j).eval a)
    (hunit : ¬(p : ℤ) ∣ ((taylor (C b) F).coeff μ).eval a)
    (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) (hE : 2 * μ * E + 3 * μ * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  have h := integer_vertical_order_determinant (bivariateShift F a b)
    (fun j => bivariateShift (G j) a b) p hp (fun i => x i - a) (fun i => y i - b)
    hx hy μ hμ (by simpa only [bivariateShift_vertical_coeff] using hlow)
    (by simpa only [bivariateShift_vertical_coeff] using hunit)
    (fun i => by rw [bivariateShift_eval, hroot i]) E hE
  simpa only [bivariateShift_eval] using h

end
end Erdos421
