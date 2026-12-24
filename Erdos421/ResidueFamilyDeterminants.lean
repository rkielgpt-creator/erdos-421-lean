module

public import Erdos421.LocalResidueGenerators
public import Erdos421.ResidueFamilyWeights


@[expose] public section

/-! Combining every residue class in a single evaluation determinant.
The exponent depends on the sum of the actual local multiplicities. -/

namespace Erdos421
noncomputable section
open Finset Matrix
open scoped Classical

theorem plane_determinant_over_residue_family {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) ℤ)
    (p : ℕ) (hp : p.Prime) (hdegree : F.totalDegree < p)
    (a : κ → Fin 2 → ℤ) (label : ι → κ) (x : ι → Fin 2 → ℤ)
    (hred : ∀ k, planeResiduePolynomial p F (a k) ≠ 0)
    (hx : ∀ i j, (p : ℤ) ∣ x i j - a (label i) j)
    (hroot : ∀ i, MvPolynomial.eval (x i) F = 0)
    (hμ : 0 < ∑ k, planeResidueMultiplicity p F (a k))
    (E : ℕ) (hE : 2 * (∑ k, planeResidueMultiplicity p F (a k)) * E +
      3 * (∑ k, planeResidueMultiplicity p F (a k)) * Fintype.card ι ≤ (Fintype.card ι) ^ 2) :
    (p : ℤ) ^ E ∣ Matrix.det (fun i j => MvPolynomial.eval (x i) (G j)) := by
  classical
  let μ : κ → ℕ := fun k => planeResidueMultiplicity p F (a k)
  let f : ℤ →+* ZMod (p ^ E) := Int.castRingHom _
  have hlocal (k : κ) := plane_local_multiplicity_generators F p hp hdegree (a k)
    (fun i : {i : ι // label i = k} => x i.val) (hred k)
    (fun i j => by simpa only [i.property] using hx i.val j) (fun i => hroot i.val) E
  choose t ht using hlocal
  have hcoeff (k : κ) (j : ι) := ht k (G j)
  choose c hc using hcoeff
  let A : Matrix ι ((Σ k : κ, Fin (μ k)) × Fin E) (ZMod (p ^ E)) :=
    fun i uv => if label i = uv.1.1 then
      f (planeResidueCoordinates (a uv.1.1) (t uv.1.1) (x i) 0) ^ uv.2.val *
        f (planeResidueCoordinates (a uv.1.1) (t uv.1.1) (x i) 1) ^ uv.1.2.val else 0
  let B : Matrix ((Σ k : κ, Fin (μ k)) × Fin E) ι (ZMod (p ^ E)) :=
    fun uv j => c uv.1.1 j (uv.1.2, uv.2)
  have hAB : A * B = (fun i j => f (MvPolynomial.eval (x i) (G j)) :
      Matrix ι ι (ZMod (p ^ E))) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma, sum_eq_single (label i)]
    · have h := hc (label i) j ⟨i, rfl⟩
      rw [Fintype.sum_prod_type] at h
      simpa only [A, B, f, Int.coe_castRingHom, if_pos rfl, mul_comm] using h
    · intro k _ hk
      simp only [A, B, if_neg (Ne.symm hk), zero_mul, sum_const_zero]
    · simp
  have hcol (i : ι) (uv : (Σ k : κ, Fin (μ k)) × Fin E) :
      (f p) ^ (uv.2.val + uv.1.2.val) ∣ A i uv := by
    dsimp [A]
    split_ifs with h
    · have hz (j : Fin 2) : (p : ℤ) ∣ planeResidueCoordinates (a uv.1.1) (t uv.1.1) (x i) j :=
        planeResidueCoordinates_dvd (a uv.1.1) (x i) p (t uv.1.1)
          (fun j => by simpa only [h] using hx i j) j
      rw [pow_add]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (f.map_dvd (hz 0)) _)
        (pow_dvd_pow_of_dvd (f.map_dvd (hz 1)) _)
    · exact dvd_zero _
  have hdiv := residue_family_generator_divisibility μ E hμ A B (f p) hcol E hE
  have hpzero : (f p) ^ E = 0 := by
    rw [map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  rw [hAB, hpzero, zero_dvd_iff] at hdiv
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ E)).mp
  let M : Matrix ι ι ℤ := fun i j => MvPolynomial.eval (x i) (G j)
  change f M.det = 0
  rw [f.map_det M]
  exact hdiv

end
end Erdos421
