module

public import Erdos421.MonicCurveIntersection
public import Erdos421.PlaneCoordinatePreparation
public import Erdos421.PlaneResidueClasses


@[expose] public section

/-! The affine degree-product intersection bound over any field.
An irreducible equation and a polynomial not divisible by it have at most the
product of their total degrees in distinct common rational points. -/

namespace Erdos421
noncomputable section
open Polynomial

variable {K : Type*} [Field K]
open scoped Classical

theorem plane_intersection_bound_of_prepared_coordinates {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) K) (hF : Irreducible F)
    (G : MvPolynomial (Fin 2) K) (hG : ¬F ∣ G)
    (t c : K) (hc : c ≠ 0)
    (hdegree : (planeAsBivariate (planeShear t F)).natDegree = F.totalDegree)
    (hlead : (planeAsBivariate (planeShear t F)).leadingCoeff = C c)
    (x : ι → Fin 2 → K) (hinj : Function.Injective x)
    (hx : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hy : ∀ i, MvPolynomial.eval (x i) G = 0) :
    Fintype.card ι ≤ F.totalDegree * G.totalDegree := by
  let e := (planeShearEquiv t).trans (planeBivariateEquiv (K := K))
  have he (P : MvPolynomial (Fin 2) K) : e P = planeAsBivariate (planeShear t P) := rfl
  have hFirr : Irreducible (e F) := (MulEquiv.irreducible_iff e).mpr hF
  have hFG : ¬e F ∣ e G := by
    intro h
    apply hG
    have h' := e.symm.toRingHom.map_dvd h
    change e.symm (e F) ∣ e.symm (e G) at h'
    simpa only [RingEquiv.symm_apply_apply] using h'
  have hdF : BivariateDegreeLE (e F) (e F).natDegree := by
    rw [he, hdegree]
    simpa only [planeShear_totalDegree] using planeAsBivariate_degreeLE (planeShear t F)
  have hdG : BivariateDegreeLE (e G) G.totalDegree := by
    rw [he]
    simpa only [planeShear_totalDegree] using planeAsBivariate_degreeLE (planeShear t G)
  have hev (P : MvPolynomial (Fin 2) K) (i : ι) :
      (e P).evalEval (x i 0 - t * x i 1) (x i 1) = MvPolynomial.eval (x i) P := by
    have h := planeAsBivariate_eval (planeShear t P) ![x i 0 - t * x i 1, x i 1]
    rw [planeShear_eval] at h
    have hv : ![x i 0 - t * x i 1 + t * x i 1, x i 1] = x i := by
      funext j
      fin_cases j <;> simp
    simpa only [he, Matrix.cons_val_zero, Matrix.cons_val_one, hv] using h
  have hinj' : Function.Injective (fun i => (x i 0 - t * x i 1, x i 1)) := by
    intro i j hij
    have h0 := congrArg Prod.fst hij
    have h1 := congrArg Prod.snd hij
    dsimp only at h0 h1
    apply hinj
    funext k
    fin_cases k
    · change x i 0 = x j 0
      rw [h1] at h0
      simpa only [sub_add_cancel] using congrArg (fun z : K => z + t * x j 1) h0
    · exact h1
  have h := constant_leading_bivariate_intersection_bound (e F) hFirr c hc hlead hdF
    (e G) hFG G.totalDegree hdG (fun i => x i 0 - t * x i 1) (fun i => x i 1)
    hinj' (fun i => by rw [hev, hx i]) (fun i => by rw [hev, hy i])
  simpa only [he, hdegree] using h

theorem plane_intersection_bound_of_infinite_field [Infinite K] {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) K) (hF : Irreducible F)
    (G : MvPolynomial (Fin 2) K) (hG : ¬F ∣ G)
    (x : ι → Fin 2 → K) (hinj : Function.Injective x)
    (hx : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hy : ∀ i, MvPolynomial.eval (x i) G = 0) :
    Fintype.card ι ≤ F.totalDegree * G.totalDegree := by
  obtain ⟨t, c, hc, hdegree, hlead⟩ := exists_constant_leading_shear F hF.ne_zero
  exact plane_intersection_bound_of_prepared_coordinates F hF G hG
    t c hc hdegree hlead x hinj hx hy

theorem plane_intersection_bound {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) K) (hF : Irreducible F)
    (G : MvPolynomial (Fin 2) K) (hG : ¬F ∣ G)
    (x : ι → Fin 2 → K) (hinj : Function.Injective x)
    (hx : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hy : ∀ i, MvPolynomial.eval (x i) G = 0) :
    Fintype.card ι ≤ F.totalDegree * G.totalDegree := by
  obtain hfin | hinf := finite_or_infinite K
  · letI : Fintype K := Fintype.ofFinite K
    by_cases hsmall : Fintype.card K ≤ F.totalDegree
    · have hG0 : G ≠ 0 := by
        intro h
        exact hG (by rw [h]; exact dvd_zero F)
      have hpoints := Finset.card_le_card_of_injOn x
        (s := Finset.univ)
        (t := Finset.univ.filter fun z : Fin 2 → K => MvPolynomial.eval z G = 0)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy i⟩)
        hinj.injOn
      rw [Finset.card_univ] at hpoints
      exact (hpoints.trans (plane_field_zeros_card_le G hG0)).trans
        (by simpa only [mul_comm] using Nat.mul_le_mul_left G.totalDegree hsmall)
    · have hcard : (F.totalDegree : Cardinal) < Cardinal.mk K := by
        simpa only [Cardinal.mk_fintype, Nat.cast_lt] using Nat.lt_of_not_ge hsmall
      obtain ⟨t, c, hc, hdegree, hlead⟩ :=
        exists_constant_leading_shear_of_card F hF.ne_zero hcard
      exact plane_intersection_bound_of_prepared_coordinates F hF G hG
        t c hc hdegree hlead x hinj hx hy
  · exact plane_intersection_bound_of_infinite_field F hF G hG x hinj hx hy

end
end Erdos421
