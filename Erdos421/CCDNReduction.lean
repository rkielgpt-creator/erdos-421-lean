module

public import Erdos421.PlanePointCounts
public import Erdos421.CCDNUniformDegree


@[expose] public section

namespace Erdos421
noncomputable section
open MvPolynomial Finset Filter Topology

theorem ccdn_per_factor_bound {C N d k : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hd : 2 ≤ d) (hdk : d ≤ 2 * k)
    (hthree : d ^ (3 : ℕ) * N ^ (1 / d) ≤
      ccdnCubicConstant * N ^ (1 / 2 : ℝ)) :
    C * d ^ (3 : ℕ) * N ^ (1 / d) * (Real.log N + d) ≤
      (C * (ccdnCubicConstant + 16)) *
        (N ^ (1 / 2 : ℝ) * (Real.log N + 1) + k ^ (4 : ℕ) * N ^ (1 / k)) := by
  have hfour := ccdn_quartic_degree_bound hN hd hdk
  have hlog := Real.log_nonneg hN
  have ht := mul_le_mul_of_nonneg_right hthree hlog
  have hs := add_le_add ht hfour
  have hcoeff := ccdnCubicConstant_pos.le
  have hhalf := Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hN).le (1 / 2 : ℝ)
  have hkterm : 0 ≤ k ^ (4 : ℕ) * N ^ (1 / k) := by positivity
  have hbudget :
      d ^ (3 : ℕ) * N ^ (1 / d) * (Real.log N + d) ≤
        (ccdnCubicConstant + 16) *
          (N ^ (1 / 2 : ℝ) * (Real.log N + 1) + k ^ (4 : ℕ) * N ^ (1 / k)) := by
    nlinarith [mul_nonneg hcoeff hhalf, mul_nonneg hcoeff hkterm,
      mul_nonneg hhalf hlog]
  convert mul_le_mul_of_nonneg_left hbudget hC using 1 <;> ring

theorem plane_collision_count_of_uniform_factor_bound
    {F G : Polynomial ℚ} (hG : 0 < G.natDegree) (hdeg : G.natDegree < F.natDegree)
    (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ P ∈ planeFactors (planeCollision F G),
      ((planeNatPoints P N).card : ℝ) ≤ B) :
    ((planeNatPoints (planeCollision F G) N).card : ℝ) ≤ (F.natDegree : ℝ) * B := by
  classical
  let S := (planeFactors (planeCollision F G)).toFinset
  have hcard := planeNatPoints_card_le_factor_sum (planeCollision_ne_zero hG hdeg) N
  have hcardR : ((planeNatPoints (planeCollision F G) N).card : ℝ) ≤
      ∑ P ∈ S, ((planeNatPoints P N).card : ℝ) := by exact_mod_cast hcard
  have hsum : (∑ P ∈ S, ((planeNatPoints P N).card : ℝ)) ≤ (S.card : ℝ) * B := by
    calc
      _ ≤ ∑ _P ∈ S, B := sum_le_sum (fun P hP => hbound P (List.mem_toFinset.mp hP))
      _ = (S.card : ℝ) * B := by simp
  have hcount : S.card ≤ F.natDegree := by
    apply le_trans (List.toFinset_card_le _)
    exact collision_factor_count hG hdeg
  exact (hcardR.trans hsum).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hB)

/-- Complete derivation of the manuscript's collision estimate from the precise
plane-curve CCDN input. The source theorem remains an explicit hypothesis. -/
theorem collisionCurveBound_of_ccdn (hccdn : CCDNPlaneBound) :
    CollisionCurveBound manuscriptTheta := by
  obtain ⟨C, hC, hsource⟩ := hccdn
  have hevent := eventually_ccdn_cubic_degree_bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hevent
  refine ⟨C * (ccdnCubicConstant + 16), mul_pos hC (by have := ccdnCubicConstant_pos; linarith),
    max N₀ 2, le_max_right _ _, ?_⟩
  intro N hN F G hG hdeg hsize
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcubic := hN₀ N ((le_max_left N₀ 2).trans hN)
  let Fq := F.map (Int.castRingHom ℚ)
  let Gq := G.map (Int.castRingHom ℚ)
  have hFq : Fq.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) F
  have hGq : Gq.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) G
  have hGpos : 0 < Gq.natDegree := by omega
  have hdegrees : Gq.natDegree < Fq.natDegree := by omega
  let B : ℝ := (C * (ccdnCubicConstant + 16)) *
    ((N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N + 1) +
      (F.natDegree : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ (1 / (F.natDegree : ℝ)))
  have hB : 0 ≤ B := by
    have hlog := Real.log_nonneg hN1
    have hc := ccdnCubicConstant_pos
    dsimp [B]
    positivity
  have hbound : ∀ P ∈ planeFactors (planeCollision Fq Gq),
      ((planeNatPoints P N).card : ℝ) ≤ B := by
    intro P hP
    have hPirr := planeFactors_irreducible hP
    have hP2 := collision_factor_degree_ge_two hGpos hdegrees hP
    have hPk := collision_factor_degree_le hGpos hdegrees hP
    rw [hFq] at hPk
    have hP2R : (2 : ℝ) ≤ P.totalDegree := by exact_mod_cast hP2
    have hPkR : (P.totalDegree : ℝ) ≤ 2 * (F.natDegree : ℝ) := by exact_mod_cast hPk
    have hPD : (P.totalDegree : ℝ) ≤ 4 * (N : ℝ) ^ manuscriptTheta := by linarith
    have h3 := hcubic _ hP2R hPD
    have hsourceP := hsource P hPirr N hN2
    have hnat : ((planeNatPoints P N).card : ℝ) ≤ ((planeIntPoints P N).card : ℝ) :=
      Nat.cast_le.mpr (planeNatPoints_card_le_int P N)
    exact (hnat.trans hsourceP).trans (ccdn_per_factor_bound hC.le hN1 hP2R hPkR h3)
  have htotal := plane_collision_count_of_uniform_factor_bound hGpos hdegrees N B hB hbound
  rw [hFq] at htotal
  rw [curvePointCount_eq_planeNatPoints]
  change ((planeNatPoints (planeCollision Fq Gq) N).card : ℝ) ≤ _
  convert htotal using 1
  dsimp [B]
  ring

end
end Erdos421
