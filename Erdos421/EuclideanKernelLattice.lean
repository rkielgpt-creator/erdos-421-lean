module

public import Erdos421.RealKernelBasis
public import Erdos421.IntegerKernelDeterminant
public import Erdos421.LatticeGramCovolume


@[expose] public section

/-! The integer kernel as a genuine discrete, full-rank lattice in the
Euclidean real kernel. Its Haar covolume is the normalized Gram determinant. -/

namespace Erdos421
noncomputable section
open Matrix Module
open scoped Classical RealInnerProductSpace

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

def euclideanKernel (A : Matrix ι κ ℤ) : Submodule ℝ (EuclideanSpace ℝ κ) :=
  (LinearMap.ker (realMatrix A).mulVecLin).comap (EuclideanSpace.equiv κ ℝ).toLinearMap

instance euclideanKernel_measurable (A : Matrix ι κ ℤ) : MeasurableSpace (euclideanKernel A) :=
  borel (euclideanKernel A)

instance euclideanKernel_borel (A : Matrix ι κ ℤ) : BorelSpace (euclideanKernel A) := ⟨rfl⟩

def euclideanKernelEquiv (A : Matrix ι κ ℤ) :
    euclideanKernel A ≃ₗ[ℝ] LinearMap.ker (realMatrix A).mulVecLin :=
  (EuclideanSpace.equiv κ ℝ).toLinearEquiv.ofSubmodule' _

def euclideanKernelBasis (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) : Basis τ ℝ (euclideanKernel A) :=
  (realKernelBasis A hA b).map (euclideanKernelEquiv A).symm

theorem euclideanKernelBasis_apply (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) (t : τ) (k : κ) :
    (euclideanKernelBasis A hA b t : EuclideanSpace ℝ κ) k = ((b t : κ → ℤ) k : ℝ) := by
  exact realKernelBasis_apply A hA b t k

def integerKernelEuclideanEmbedding (A : Matrix ι κ ℤ) :
    LinearMap.ker A.mulVecLin →ₗ[ℤ] euclideanKernel A where
  toFun v := ⟨(EuclideanSpace.equiv κ ℝ).symm (fun k => ((v : κ → ℤ) k : ℝ)), by
    change realMatrix A *ᵥ (fun k => ((v : κ → ℤ) k : ℝ)) = 0
    ext i
    have h := congrArg (fun z : ℤ => (z : ℝ)) (congr_fun v.property i)
    simpa only [realMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.cast_sum, Int.cast_mul, Int.coe_castRingHom, Pi.zero_apply, Int.cast_zero] using h⟩
  map_add' v w := by
    apply Subtype.ext
    ext k
    exact Int.cast_add _ _
  map_smul' z v := by
    apply Subtype.ext
    ext k
    change ((z * (v : κ → ℤ) k : ℤ) : ℝ) = z • ((v : κ → ℤ) k : ℝ)
    simp only [Int.cast_mul, zsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem integerKernelEuclideanEmbedding_apply (A : Matrix ι κ ℤ)
    (v : LinearMap.ker A.mulVecLin) (k : κ) :
    (integerKernelEuclideanEmbedding A v : EuclideanSpace ℝ κ) k = ((v : κ → ℤ) k : ℝ) := rfl

def integerKernelLattice (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) : Submodule ℤ (euclideanKernel A) :=
  Submodule.span ℤ (Set.range (euclideanKernelBasis A hA b))

instance integerKernelLattice_discrete (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    DiscreteTopology (integerKernelLattice A hA b) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (euclideanKernelBasis A hA b))))

instance integerKernelLattice_isZLattice (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    IsZLattice ℝ (integerKernelLattice A hA b) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (euclideanKernelBasis A hA b))))

def integerKernelLatticeEquiv (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    LinearMap.ker A.mulVecLin ≃ₗ[ℤ] integerKernelLattice A hA b :=
  b.equiv ((euclideanKernelBasis A hA b).restrictScalars ℤ) (Equiv.refl τ)

theorem integerKernelLatticeEquiv_embedding (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    (integerKernelLattice A hA b).subtype.comp (integerKernelLatticeEquiv A hA b).toLinearMap =
      integerKernelEuclideanEmbedding A := by
  apply b.ext
  intro t
  apply Subtype.ext
  ext k
  have hEq : integerKernelLatticeEquiv A hA b (b t) = (euclideanKernelBasis A hA b).restrictScalars ℤ t := by
    unfold integerKernelLatticeEquiv
    exact Basis.equiv_apply b t _ (Equiv.refl τ)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hEq, Submodule.subtype_apply]
  have h := congrArg (fun v : euclideanKernel A => (v : EuclideanSpace ℝ κ) k)
    (Basis.restrictScalars_apply ℤ (euclideanKernelBasis A hA b) t)
  exact h.trans (euclideanKernelBasis_apply A hA b t k)

theorem integerKernelLattice_eq_range (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    integerKernelLattice A hA b = LinearMap.range (integerKernelEuclideanEmbedding A) := by
  rw [← integerKernelLatticeEquiv_embedding A hA b, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

theorem euclideanKernelBasis_gram (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    (fun s t => ⟪euclideanKernelBasis A hA b s, euclideanKernelBasis A hA b t⟫) =
      realMatrix (integerKernelBasisMatrix A b * (integerKernelBasisMatrix A b).transpose) := by
  ext s t
  change ⟪(euclideanKernelBasis A hA b s : EuclideanSpace ℝ κ),
      (euclideanKernelBasis A hA b t : EuclideanSpace ℝ κ)⟫ = _
  change (∑ k, (euclideanKernelBasis A hA b t : EuclideanSpace ℝ κ) k *
      (euclideanKernelBasis A hA b s : EuclideanSpace ℝ κ) k) =
    ((∑ k, (b s : κ → ℤ) k * (b t : κ → ℤ) k : ℤ) : ℝ)
  simp only [euclideanKernelBasis_apply, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem integer_kernel_lattice_covolume (A : Matrix ι κ ℤ)
    (hA : ∃ f : ι → κ, (A.submatrix id f).det ≠ 0)
    (b : Basis τ ℤ (LinearMap.ker A.mulVecLin)) :
    ZLattice.covolume (integerKernelLattice A hA b) =
      Real.sqrt ((A * A.transpose).det : ℝ) / (maximalMinorGcd A : ℝ) := by
  change ZLattice.covolume (Submodule.span ℤ (Set.range (euclideanKernelBasis A hA b))) = _
  rw [lattice_covolume_eq_sqrt_gram _ ((euclideanKernelBasis A hA b).restrictScalars ℤ)]
  simp only [Basis.restrictScalars_apply]
  rw [euclideanKernelBasis_gram]
  have hdet : (realMatrix (integerKernelBasisMatrix A b *
      (integerKernelBasisMatrix A b).transpose)).det =
      ((integerKernelBasisMatrix A b * (integerKernelBasisMatrix A b).transpose).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det _).symm
  rw [hdet]
  exact integer_kernel_determinant_formula A hA b

end
end Erdos421
