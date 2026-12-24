module

public import Erdos421.PlaneFactors
public import Erdos421.AnalyticObligations
public import Mathlib.Data.Finset.Union


@[expose] public section

namespace Erdos421
noncomputable section
open MvPolynomial Finset

def planeNatPoints (P : MvPolynomial (Fin 2) ℚ) (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 0 N).product (Icc 0 N)).filter
    (fun xy => eval ![(xy.1 : ℚ), (xy.2 : ℚ)] P = 0)

def planeIntPoints (P : MvPolynomial (Fin 2) ℚ) (N : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Icc (-(N : ℤ)) N).product (Icc (-(N : ℤ)) N)).filter
    (fun xy => eval ![(xy.1 : ℚ), (xy.2 : ℚ)] P = 0)

/-- Explicit unproved source input: the plane case of CCDN Theorem 3,
restricted to integer box radii at least two. Irreducibility is over ℚ. -/
def CCDNPlaneBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : MvPolynomial (Fin 2) ℚ, Irreducible P →
    ∀ N : ℕ, 2 ≤ N →
      ((planeIntPoints P N).card : ℝ) ≤
        C * (P.totalDegree : ℝ) ^ (3 : ℕ) * (N : ℝ) ^ (1 / (P.totalDegree : ℝ)) *
          (Real.log N + P.totalDegree)

theorem planeNatPoints_card_le_int (P : MvPolynomial (Fin 2) ℚ) (N : ℕ) :
    (planeNatPoints P N).card ≤ (planeIntPoints P N).card := by
  classical
  apply card_le_card_of_injOn (fun xy : ℕ × ℕ => ((xy.1 : ℤ), (xy.2 : ℤ)))
  · intro xy hxy
    obtain ⟨hbox, hz⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hbox
    obtain ⟨hx0, hxN⟩ := mem_Icc.mp hx
    obtain ⟨hy0, hyN⟩ := mem_Icc.mp hy
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · change -(N : ℤ) ≤ (xy.1 : ℤ)
      omega
    · change (xy.1 : ℤ) ≤ (N : ℤ)
      exact_mod_cast hxN
    · change -(N : ℤ) ≤ (xy.2 : ℤ)
      omega
    · change (xy.2 : ℤ) ≤ (N : ℤ)
      exact_mod_cast hyN
    · simpa using hz
  · intro x hx y hy h
    apply Prod.ext
    · exact Int.ofNat.inj (congrArg Prod.fst h)
    · exact Int.ofNat.inj (congrArg Prod.snd h)

theorem planeNatPoints_factor_cover {P : MvPolynomial (Fin 2) ℚ}
    (hP : P ≠ 0) (N : ℕ) :
    planeNatPoints P N ⊆
      (planeFactors P).toFinset.biUnion (fun Q => planeNatPoints Q N) := by
  classical
  intro xy hxy
  obtain ⟨hbox, hz⟩ := mem_filter.mp hxy
  obtain ⟨Q, hQ, hzero⟩ := planeFactors_zero_cover hP _ hz
  exact mem_biUnion.mpr ⟨Q, List.mem_toFinset.mpr hQ, mem_filter.mpr ⟨hbox, hzero⟩⟩

theorem planeNatPoints_card_le_factor_sum {P : MvPolynomial (Fin 2) ℚ}
    (hP : P ≠ 0) (N : ℕ) :
    (planeNatPoints P N).card ≤
      ∑ Q ∈ (planeFactors P).toFinset, (planeNatPoints Q N).card :=
  (card_le_card (planeNatPoints_factor_cover hP N)).trans (card_biUnion_le)

theorem rational_eval_map (F : Polynomial ℤ) (n : ℕ) :
    (F.map (Int.castRingHom ℚ)).eval (n : ℚ) = ((F.eval (n : ℤ) : ℤ) : ℚ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  rfl

theorem curvePointCount_eq_planeNatPoints (F G : Polynomial ℤ) (N : ℕ) :
    curvePointCount F G N =
      (planeNatPoints (planeCollision (F.map (Int.castRingHom ℚ))
        (G.map (Int.castRingHom ℚ))) N).card := by
  classical
  unfold curvePointCount
  congr 1
  ext xy
  simp [curvePointCount, planeNatPoints, planeCollision, rational_eval_map, sub_eq_zero]

end
end Erdos421
