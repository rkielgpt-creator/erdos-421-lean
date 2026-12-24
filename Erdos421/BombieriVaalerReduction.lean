module

public import Erdos421.KernelMinkowski
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

/-! The exact Bombieri–Vaaler small-vector statement follows from the
cube-section lower bound. All arithmetic, lattice identification, and
Minkowski steps are proved. The Vaaler volume inequality remains the
explicit hypothesis of this reduction; it is not an axiom. -/

namespace Erdos421
noncomputable section
open Matrix Module MeasureTheory
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem normalized_gram_determinant_pos (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0) :
    0 < Real.sqrt ((A * A.transpose).det : ℝ) / (maximalMinorGcd A : ℝ) := by
  let b := Module.finBasis ℤ (LinearMap.ker A.mulVecLin)
  rw [← integer_kernel_lattice_covolume A hA b]
  exact ZLattice.covolume_pos (integerKernelLattice A hA b) volume

theorem integer_row_gram_determinant_pos (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0) : 0 < (A * A.transpose).det := by
  have h := normalized_gram_determinant_pos A hA
  have hgcd : (0 : ℝ) < maximalMinorGcd A := by
    exact_mod_cast (maximalMinorGcd_pos_iff A).mpr hA
  have hs : 0 < Real.sqrt ((A * A.transpose).det : ℝ) := by
    have hm := mul_pos h hgcd
    simpa only [div_mul_cancel₀ _ (ne_of_gt hgcd)] using hm
  exact_mod_cast (Real.sqrt_pos.mp hs)

theorem bombieri_vaaler_of_cube_section_bound (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (hcard : Fintype.card ι < Fintype.card κ)
    (hsection : ∀ R : ℝ, 0 < R →
      ENNReal.ofReal ((2 * R) ^ finrank ℝ (euclideanKernel A)) ≤ volume (kernelCube A R)) :
    ∃ v : κ → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 ∧
      ∀ k, |(v k : ℝ)| ≤
        (Real.sqrt ((A * A.transpose).det : ℝ) / (maximalMinorGcd A : ℝ)) ^
          (1 / ((Fintype.card κ - Fintype.card ι : ℕ) : ℝ)) := by
  let b := Module.finBasis ℤ (LinearMap.ker A.mulVecLin)
  let r := finrank ℤ (LinearMap.ker A.mulVecLin)
  have hrank := integer_kernel_finrank A hA
  have hr : 0 < r := by dsimp [r]; omega
  have hdiff : r = Fintype.card κ - Fintype.card ι := by dsimp [r]; omega
  let δ := Real.sqrt ((A * A.transpose).det : ℝ) / (maximalMinorGcd A : ℝ)
  have hδ : 0 < δ := normalized_gram_determinant_pos A hA
  let R := δ ^ (r : ℝ)⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos hδ _
  have hRpow : R ^ r = δ := Real.rpow_inv_natCast_pow hδ.le (ne_of_gt hr)
  have hdim : finrank ℝ (euclideanKernel A) = r := by
    simpa only [Fintype.card_fin] using euclidean_kernel_finrank A hA b
  have hvolume := hsection R hR
  rw [hdim, mul_pow, hRpow] at hvolume
  obtain ⟨v, hv, hz, hb⟩ := kernel_small_vector_of_section_measure A hA b
    (by simpa only [Fintype.card_fin] using hr) R
    (by simpa only [Fintype.card_fin] using hvolume)
  refine ⟨v, hv, hz, ?_⟩
  intro k
  simpa only [R, δ, hdiff, one_div] using hb k

end
end Erdos421
