module

public import Erdos421.PlaneResidueClasses


@[expose] public section

/-! A finite auxiliary-polynomial cover at one prime. Singular residue points
are permitted, using the full vertical-degree determinant estimate. The explicit
size inequality is retained: this theorem does not assert that a sufficiently
small prime exists for the uniform CCDN bound. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

theorem plane_auxiliary_cover_at_prime {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) (c : ℤ)
    (hlead : (planeAsBivariate F).leadingCoeff = Polynomial.C c)
    (hdeg : 0 < (planeAsBivariate F).natDegree)
    (m : MonomialOrder (Fin 2)) (e : ι → Fin 2 →₀ ℕ) (he : Function.Injective e)
    (hstandard : ∀ j, ¬m.degree (map (Int.castRingHom ℚ) F) ≤ e j)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (p : ℕ) (hp : p.Prime) (hc : ¬(p : ℤ) ∣ c)
    (x : κ → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0)
    (E : ℕ) (hE : 2 * (planeAsBivariate F).natDegree * E +
      3 * (planeAsBivariate F).natDegree * Fintype.card ι ≤ (Fintype.card ι) ^ 2)
    (B : ℤ) (hbox : ∀ i j, |x i j| ≤ B)
    (hlarge : (Nat.factorial (Fintype.card ι) : ℤ) *
      B ^ (∑ j, (e j).sum fun _ a => a) < (p : ℤ) ^ E) :
    ∃ S : Finset (MvPolynomial (Fin 2) ℤ), S.card ≤ F.totalDegree * p ∧
      (∀ P ∈ S, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        ¬map (Int.castRingHom ℚ) F ∣ map (Int.castRingHom ℚ) P) ∧
      ∀ i, ∃ P ∈ S, eval (x i) P = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let r (i : κ) : Fin 2 → ZMod p := fun j => x i j
  let A : Finset (Fin 2 → ZMod p) := univ.image r
  have hA : A.card ≤ F.totalDegree * p := integer_curve_residue_classes_card_le
    F p hp (plane_mod_ne_zero_of_constant_leading F c hlead p hc) x hroot
  have hlocal (a : Fin 2 → ZMod p) :
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        (∀ i : {i : κ // r i = a}, eval (x i.val) P = 0) ∧
        ¬map (Int.castRingHom ℚ) F ∣ map (Int.castRingHom ℚ) P := by
    apply plane_auxiliary_at_unit_leading_residue F hF c hlead hdeg m e he hstandard d hd
      p hp hc (fun j => (a j).val) (fun i : {i : κ // r i = a} => x i.val)
      _ (fun i => hroot i.val) E hE B (fun i j => hbox i.val j) hlarge
    intro i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact sub_eq_zero.mpr (congrFun i.property j)
  choose P hP0 hPd hProot hPnd using hlocal
  refine ⟨A.image P, card_image_le.trans hA, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨a, _, rfl⟩ := mem_image.mp hQ
    exact ⟨hP0 a, hPd a, hPnd a⟩
  · intro i
    refine ⟨P (r i), mem_image.mpr ⟨r i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, rfl⟩, ?_⟩
    exact hProot (r i) ⟨i, rfl⟩

end
end Erdos421
