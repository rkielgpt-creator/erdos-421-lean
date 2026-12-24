module

public import Erdos421.DeterminantBounds
public import Erdos421.DeterminantKernel
public import Mathlib.Algebra.Order.Group.Int.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Eval.Degree


@[expose] public section

/-! Local determinant divisibility from weighted generators, with a complete
specialization to polynomial functions of one integer parameter. This does not
assert that an arbitrary curve has such a parametrization. -/

namespace Erdos421
noncomputable section
open Matrix Finset Polynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem determinant_weighted_generators {R : Type*} [CommRing R]
    (A : Matrix ι κ R) (B : Matrix κ ι R)
    (p : R) (w : κ → ℕ) (E : ℕ)
    (hcol : ∀ i j, p ^ w j ∣ A i j)
    (hweight : ∀ f : ι → κ, Function.Injective f → E ≤ ∑ i, w (f i)) :
    p ^ E ∣ (A * B).det := by
  classical
  rw [determinant_rectangular_product]
  apply dvd_sum
  intro f _
  by_cases hf : Function.Injective f
  · apply dvd_mul_of_dvd_left
    have h := determinant_column_divisibility (A.submatrix id f)
      (fun j => p ^ w (f j)) (fun i j => hcol i (f j))
    rw [prod_pow_eq_pow_sum] at h
    exact (pow_dvd_pow p (hweight f hf)).trans h
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, exists_prop] using hf
    have hz : (A.submatrix id f).det = 0 :=
      det_zero_of_column_eq hne (fun k => by simp [submatrix_apply, hij])
    rw [hz, zero_mul]
    exact dvd_zero _

theorem determinant_approximate_weighted_generators (M : Matrix ι ι ℤ)
    (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ) (p : ℤ) (w : κ → ℕ) (E : ℕ)
    (hcol : ∀ i j, p ^ w j ∣ A i j)
    (hweight : ∀ f : ι → κ, Function.Injective f → E ≤ ∑ i, w (f i))
    (happrox : ∀ i j, p ^ E ∣ M i j - (A * B) i j) : p ^ E ∣ M.det := by
  have hdiff := determinant_congruence M (A * B) (p ^ E) happrox
  have hprod := determinant_weighted_generators A B p w E hcol hweight
  simpa only [sub_add_cancel] using dvd_add hdiff hprod

omit [DecidableEq ι] [Fintype κ] in
theorem sum_distinct_naturals_lower_bound (f : ι → ℕ) (hf : Function.Injective f) :
    (∑ j ∈ range (Fintype.card ι), j) ≤ ∑ i, f i := by
  classical
  let g : ι → ℤ := fun i => f i
  have hg : Function.Injective g := Int.ofNat_injective.comp hf
  have h := Finset.sum_range_le_sum (s := univ.image g) (c := 0) (by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact Int.natCast_nonneg (f i))
  rw [card_image_of_injective _ hg, card_univ, sum_image (fun i _ j _ hij => hg hij)] at h
  simp only [zero_add, g] at h
  have h' : ((∑ j ∈ range (Fintype.card ι), j : ℕ) : ℤ) ≤ ((∑ i, f i : ℕ) : ℤ) := by
    simpa only [Nat.cast_sum] using h
  exact_mod_cast h'

omit [Fintype κ] in
theorem polynomial_evaluation_local_divisibility (F : ι → Polynomial ℤ) (x : ι → ℤ)
    (p a : ℤ) (hx : ∀ i, p ∣ x i - a) :
    p ^ (∑ j ∈ range (Fintype.card ι), j) ∣ Matrix.det (fun i j => (F j).eval (x i)) := by
  classical
  let G : ι → Polynomial ℤ := fun j => taylor a (F j)
  let D : ℕ := (univ.sup fun j => (G j).natDegree) + 1
  have hD (j : ι) : (G j).natDegree < D :=
    Nat.lt_succ_of_le (le_sup (f := fun j => (G j).natDegree) (mem_univ j))
  let A : Matrix ι (Fin D) ℤ := fun i j => (x i - a) ^ j.val
  let B : Matrix (Fin D) ι ℤ := fun j k => (G k).coeff j.val
  have hAB : A * B = (fun i j => (F j).eval (x i) : Matrix ι ι ℤ) := by
    ext i j
    rw [Matrix.mul_apply, ← taylor_eval_sub a (F j) (x i), eval_eq_sum_range' (hD j),
      ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [← hAB]
  apply determinant_weighted_generators A B p Fin.val _
  · intro i j
    exact pow_dvd_pow_of_dvd (hx i) j.val
  · intro f hf
    exact sum_distinct_naturals_lower_bound (fun i => (f i).val) (Fin.val_injective.comp hf)

omit [Fintype κ] in
theorem polynomial_evaluation_local_divisibility_explicit (F : ι → Polynomial ℤ)
    (x : ι → ℤ) (p a : ℤ) (hx : ∀ i, p ∣ x i - a) :
    p ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) ∣
      Matrix.det (fun i j => (F j).eval (x i)) := by
  simpa only [sum_range_id] using polynomial_evaluation_local_divisibility F x p a hx

end
end Erdos421
