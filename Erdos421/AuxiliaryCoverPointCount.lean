module

public import Erdos421.PlaneIntersectionBound
public import Erdos421.LocalAuxiliaryCover


@[expose] public section

/-! Converting a finite auxiliary-polynomial cover to an actual point count,
using the proved degree-product intersection bound. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

theorem integer_auxiliary_cover_point_bound {κ : Type*} [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (hF : Irreducible (map (Int.castRingHom ℚ) F))
    (x : κ → Fin 2 → ℤ) (hinj : Function.Injective x)
    (hroot : ∀ i, eval (x i) F = 0)
    (S : Finset (MvPolynomial (Fin 2) ℤ)) (d : ℕ)
    (hdegree : ∀ P ∈ S, P.totalDegree ≤ d)
    (hnotdiv : ∀ P ∈ S, ¬map (Int.castRingHom ℚ) F ∣ map (Int.castRingHom ℚ) P)
    (hcover : ∀ i, ∃ P ∈ S, eval (x i) P = 0) :
    Fintype.card κ ≤ S.card * F.totalDegree * d := by
  let T (P : MvPolynomial (Fin 2) ℤ) := univ.filter (fun i : κ => eval (x i) P = 0)
  have heval (P : MvPolynomial (Fin 2) ℤ) (i : κ) :
      eval (fun j => (x i j : ℚ)) (map (Int.castRingHom ℚ) P) = (eval (x i) P : ℚ) := by
    simpa only [eval_map, Int.coe_castRingHom, Function.comp_def] using
      (eval₂_comp (Int.castRingHom ℚ) (x i) P).symm
  have hT (P : MvPolynomial (Fin 2) ℤ) (hP : P ∈ S) : (T P).card ≤ F.totalDegree * d := by
    have h := plane_intersection_bound (map (Int.castRingHom ℚ) F) hF
      (map (Int.castRingHom ℚ) P) (hnotdiv P hP)
      (fun i : T P => fun j => (x i.val j : ℚ))
      (fun i j hij => Subtype.ext (hinj (by
        funext k
        exact Int.cast_injective (congrFun hij k))))
      (fun i => by rw [heval, hroot i.val, Int.cast_zero])
      (fun i => by rw [heval, (mem_filter.mp i.property).2, Int.cast_zero])
    apply (show (T P).card ≤ _ by simpa only [Fintype.card_coe] using h).trans
    exact Nat.mul_le_mul (plane_totalDegree_map_le _ F)
      ((plane_totalDegree_map_le _ P).trans (hdegree P hP))
  have hsub : (univ : Finset κ) ⊆ S.biUnion T := by
    intro i _
    obtain ⟨P, hP, hi⟩ := hcover i
    exact mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hsum := (card_le_card hsub).trans card_biUnion_le
  have hsum' := sum_le_sum hT
  simp only [sum_const, smul_eq_mul, card_univ] at hsum hsum'
  exact hsum.trans (by simpa only [mul_assoc] using hsum')

theorem plane_point_count_at_prime {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (hF : Irreducible (map (Int.castRingHom ℚ) F))
    (c : ℤ) (hlead : (planeAsBivariate F).leadingCoeff = Polynomial.C c)
    (hdeg : 0 < (planeAsBivariate F).natDegree)
    (m : MonomialOrder (Fin 2)) (e : ι → Fin 2 →₀ ℕ) (he : Function.Injective e)
    (hstandard : ∀ j, ¬m.degree (map (Int.castRingHom ℚ) F) ≤ e j)
    (d : ℕ) (hd : ∀ j, (e j).sum (fun _ a => a) ≤ d)
    (p : ℕ) (hp : p.Prime) (hc : ¬(p : ℤ) ∣ c)
    (x : κ → Fin 2 → ℤ) (hinj : Function.Injective x)
    (hroot : ∀ i, eval (x i) F = 0)
    (E : ℕ) (hE : 2 * (planeAsBivariate F).natDegree * E +
      3 * (planeAsBivariate F).natDegree * Fintype.card ι ≤ (Fintype.card ι) ^ 2)
    (B : ℤ) (hbox : ∀ i j, |x i j| ≤ B)
    (hlarge : (Nat.factorial (Fintype.card ι) : ℤ) *
      B ^ (∑ j, (e j).sum fun _ a => a) < (p : ℤ) ^ E) :
    Fintype.card κ ≤ (F.totalDegree * p) * F.totalDegree * d := by
  have hF0 : F ≠ 0 := by
    intro hz
    exact hF.ne_zero (by rw [hz, map_zero])
  obtain ⟨S, hS, hpoly, hcover⟩ := plane_auxiliary_cover_at_prime F hF0 c hlead hdeg
    m e he hstandard d hd p hp hc x hroot E hE B hbox hlarge
  exact (integer_auxiliary_cover_point_bound F hF x hinj hroot S d
    (fun P hP => (hpoly P hP).2.1) (fun P hP => (hpoly P hP).2.2) hcover).trans
      (Nat.mul_le_mul_right d (Nat.mul_le_mul_right F.totalDegree hS))

end
end Erdos421
