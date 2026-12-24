module

public import Erdos421.EuclideanKernelLattice
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers


@[expose] public section

/-! Minkowski's convex-body argument for the actual integer kernel.
The required lower bound for the volume of a cube section is explicit.
It is not asserted or introduced as an axiom in this module. -/

namespace Erdos421
noncomputable section
open Matrix MeasureTheory Module
open scoped Classical

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

def kernelCube (A : Matrix ι κ ℤ) (R : ℝ) : Set (euclideanKernel A) :=
  {x | ∀ k, |(x : EuclideanSpace ℝ κ) k| ≤ R}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem kernelCube_symmetric (A : Matrix ι κ ℤ) (R : ℝ) :
    ∀ x ∈ kernelCube A R, -x ∈ kernelCube A R := by
  intro x hx k
  change |-(x : EuclideanSpace ℝ κ) k| ≤ R
  simpa only [abs_neg] using hx k

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem kernelCube_convex (A : Matrix ι κ ℤ) (R : ℝ) : Convex ℝ (kernelCube A R) := by
  intro x hx y hy a b ha hb hab k
  change |a * (x : EuclideanSpace ℝ κ) k + b * (y : EuclideanSpace ℝ κ) k| ≤ R
  calc
    _ ≤ |a * (x : EuclideanSpace ℝ κ) k| + |b * (y : EuclideanSpace ℝ κ) k| := abs_add_le _ _
    _ = a * |(x : EuclideanSpace ℝ κ) k| + b * |(y : EuclideanSpace ℝ κ) k| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left (hx k) ha)
      (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = R := by rw [← add_mul, hab, one_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem kernelCube_compact (A : Matrix ι κ ℤ) (R : ℝ) : IsCompact (kernelCube A R) := by
  let f := (EuclideanSpace.equiv κ ℝ).toLinearMap.comp (euclideanKernel A).subtype
  have hf : Function.Injective f :=
    (EuclideanSpace.equiv κ ℝ).injective.comp Subtype.val_injective
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hset : kernelCube A R = f ⁻¹' Set.Icc (fun _ => -R) (fun _ => R) := by
    ext x
    simp only [kernelCube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, ← forall_and, abs_le]
    rfl
  rw [hset]
  exact he.isCompact_preimage isCompact_Icc

theorem euclidean_kernel_finrank (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    finrank ℝ (euclideanKernel A) = Fintype.card τ :=
  finrank_eq_card_basis (euclideanKernelBasis A hA b)

theorem kernel_small_vector_of_section_measure (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) (hr : 0 < Fintype.card τ) (R : ℝ)
    (hvol : ENNReal.ofReal ((2 : ℝ) ^ Fintype.card τ *
      (Real.sqrt ((A * A.transpose).det : ℝ) / (maximalMinorGcd A : ℝ))) ≤
      volume (kernelCube A R)) :
    ∃ v : κ → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 ∧ ∀ k, |(v k : ℝ)| ≤ R := by
  let bE := euclideanKernelBasis A hA b
  let L := integerKernelLattice A hA b
  let F := ZSpan.fundamentalDomain bE
  haveI : Countable L.toAddSubgroup := inferInstanceAs (Countable (integerKernelLattice A hA b))
  haveI : DiscreteTopology L.toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (integerKernelLattice A hA b))
  haveI : Nontrivial (euclideanKernel A) := Module.nontrivial_of_finrank_pos
    (by rw [euclidean_kernel_finrank A hA b]; exact hr)
  have hfund : IsAddFundamentalDomain L.toAddSubgroup F volume :=
    ZSpan.isAddFundamentalDomain' bE volume
  have hF : volume F = ENNReal.ofReal (ZLattice.covolume L) := by
    have hfund' : IsAddFundamentalDomain L F volume := ZSpan.isAddFundamentalDomain bE volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund']
    exact (ENNReal.ofReal_toReal (ne_of_lt
      (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded bE)))).symm
  have hbound : volume F * 2 ^ finrank ℝ (euclideanKernel A) ≤ volume (kernelCube A R) := by
    rw [hF, integer_kernel_lattice_covolume A hA b, euclidean_kernel_finrank A hA b]
    rw [mul_comm]
    simpa only [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using hvol
  obtain ⟨x, hx, hxR⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund
    (kernelCube_symmetric A R) (kernelCube_convex A R) (kernelCube_compact A R) hbound
  let e := integerKernelLatticeEquiv A hA b
  let v := e.symm x
  have hv : (v : κ → ℤ) ≠ 0 := by
    intro h
    have hz : v = 0 := Subtype.ext h
    have he : e v = x := e.apply_symm_apply x
    rw [hz, map_zero] at he
    exact hx he.symm
  refine ⟨v, hv, v.property, ?_⟩
  have he : (x : euclideanKernel A) = integerKernelEuclideanEmbedding A v := by
    have h := LinearMap.congr_fun (integerKernelLatticeEquiv_embedding A hA b) v
    change (e v : euclideanKernel A) = _ at h
    simpa only [v, e.apply_symm_apply] using h
  rw [he] at hxR
  intro k
  exact hxR k

end
end Erdos421
