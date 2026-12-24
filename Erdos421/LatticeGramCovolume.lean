module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Real.Sqrt


@[expose] public section

/-! The Euclidean covolume of a lattice is the square root of the Gram
determinant of any integer basis. This identifies an algebraic determinant
with the Haar-measure quantity used by Minkowski's theorem. -/

namespace Erdos421
noncomputable section
open Matrix MeasureTheory Module
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
theorem orthonormal_coordinates_gram (o : OrthonormalBasis ι ℝ E) (v : ι → E) :
    (fun i j => ⟪v i, v j⟫) = (o.toBasis.toMatrix v).transpose * o.toBasis.toMatrix v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  simpa only [real_inner_comm (v i)] using (o.sum_inner_mul_inner (v i) (v j)).symm

theorem lattice_covolume_eq_sqrt_gram (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    ZLattice.covolume L = Real.sqrt (Matrix.det (fun i j => ⟪(b i : E), (b j : E)⟫)) := by
  have hcard : Fintype.card (Fin (finrank ℝ E)) = Fintype.card ι := by
    rw [Fintype.card_fin, ← ZLattice.rank ℝ L, finrank_eq_card_basis b]
  let o := (stdOrthonormalBasis ℝ E).reindex (Fintype.equivOfCardEq hcard)
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    change (volume (parallelepiped ℝ o)).toReal = 1
    rw [o.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis, hvol, mul_one,
    orthonormal_coordinates_gram o, Matrix.det_mul, Matrix.det_transpose,
    Real.sqrt_mul_self_eq_abs, Basis.det_apply]
  rfl

theorem lattice_gram_determinant_pos (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    0 < Matrix.det (fun i j => ⟪(b i : E), (b j : E)⟫) := by
  have h := ZLattice.covolume_pos L
  rw [lattice_covolume_eq_sqrt_gram L b] at h
  exact Real.sqrt_pos.mp h

end
end Erdos421
