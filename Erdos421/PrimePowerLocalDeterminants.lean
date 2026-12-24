module

public import Erdos421.MonicLocalDeterminants
public import Erdos421.SmoothLocalDeterminants
public import Mathlib.RingTheory.Nilpotent.Basic


@[expose] public section

/-! Integer local determinant estimates with a prime-to-`p` constant leading
coefficient. The reduction modulo `p^E` permits monic division without assuming
smoothness of the residue point. The degree in the exponent is the full
vertical degree of the polynomial. -/

namespace Erdos421
noncomputable section
open Polynomial Matrix

theorem integer_unit_mod_prime_power (p : ℕ) (hp : p.Prime) (c : ℤ)
    (hc : ¬(p : ℤ) ∣ c) (E : ℕ) : IsUnit (c : ZMod (p ^ E)) := by
  obtain ⟨u, hu⟩ := integer_inverse_mod_prime p hp c hc
  have hnil : IsNilpotent (1 - (u : ZMod (p ^ E)) * (c : ZMod (p ^ E))) := by
    refine ⟨E, ?_⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((1 - u * c) ^ E) (p ^ E)).mpr
      (by simpa only [Nat.cast_pow] using pow_dvd_pow_of_dvd hu E)
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_one, Int.cast_mul] using h
  have hunit : IsUnit ((u : ZMod (p ^ E)) * (c : ZMod (p ^ E))) := by
    simpa only [sub_sub_cancel] using hnil.isUnit_one_sub
  exact isUnit_of_mul_isUnit_right hunit

theorem local_curve_determinant_at_unit_leading_residue {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (F : Polynomial (Polynomial ℤ)) (c : ℤ) (hF : F.leadingCoeff = C c)
    (hdeg : 0 < F.natDegree) (G : ι → Polynomial (Polynomial ℤ))
    (p : ℕ) (hp : p.Prime) (hc : ¬(p : ℤ) ∣ c) (a b : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, (p : ℤ) ∣ x i - a) (hy : ∀ i, (p : ℤ) ∣ y i - b)
    (hroot : ∀ i, F.evalEval (x i) (y i) = 0)
    (E : ℕ) (hE : 2 * F.natDegree * E + 3 * F.natDegree * Fintype.card ι ≤
      (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => (G j).evalEval (x i) (y i)) := by
  by_cases hE0 : E = 0
  · subst E
    simp
  letI : Fact (1 < p ^ E) := ⟨one_lt_pow' hp.one_lt hE0⟩
  let f : ℤ →+* ZMod (p ^ E) := Int.castRingHom _
  let g := mapRingHom f
  have hcunit : IsUnit (f c) := integer_unit_mod_prime_power p hp c hc E
  have hlead : g F.leadingCoeff = C (f c) := by simp [g, hF]
  have hleadunit : IsUnit (g F.leadingCoeff) := hlead ▸ isUnit_C.mpr hcunit
  have hdegree : (F.map g).natDegree = F.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero g hleadunit.ne_zero
  have hmonic : IsUnit (F.map g).leadingCoeff := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero g hleadunit.ne_zero]
    exact hleadunit
  have hdiv := unit_leading_local_curve_determinant (F.map g) hmonic
    (by simpa only [hdegree] using hdeg) (fun j => (G j).map g)
    (f p) (f a) (f b) (fun i => f (x i)) (fun i => f (y i))
    (fun i => by
      have h := f.map_dvd (hx i)
      change f (p : ℤ) ∣ f (x i - a) at h
      simpa only [map_sub] using h)
    (fun i => by
      have h := f.map_dvd (hy i)
      change f (p : ℤ) ∣ f (y i - b) at h
      simpa only [map_sub] using h)
    (fun i => by rw [map_mapRingHom_evalEval, hroot i, map_zero]) E
    (by simpa only [hdegree] using hE)
  have hpzero : (f p) ^ E = 0 := by
    rw [map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  rw [hpzero, zero_dvd_iff] at hdiv
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ E)).mp
  change f (Matrix.det (fun i j => (G j).evalEval (x i) (y i))) = 0
  let M : Matrix ι ι ℤ := fun i j => (G j).evalEval (x i) (y i)
  change f M.det = 0
  rw [f.map_det M]
  convert hdiv using 1
  congr 1
  ext i j
  change f ((G j).evalEval (x i) (y i)) = ((G j).map g).evalEval (f (x i)) (f (y i))
  exact (map_mapRingHom_evalEval f (G j) (x i) (y i)).symm

end
end Erdos421
