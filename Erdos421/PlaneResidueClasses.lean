module

public import Erdos421.PlaneLocalDeterminants
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel


@[expose] public section

/-! An elementary finite-field bound and reduction of integer points to at most
`degree * p` residue classes. This is not the sharper finite-field estimate or
the accumulation over primes needed by the full CCDN theorem. -/

namespace Erdos421
noncomputable section
open MvPolynomial Finset
open scoped Classical

theorem plane_field_zeros_card_le {K : Type*} [Field K] [Fintype K]
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0) :
    (univ.filter fun x : Fin 2 → K => eval x F = 0).card ≤
      F.totalDegree * Fintype.card K := by
  classical
  have h := schwartz_zippel_totalDegree hF (univ : Finset K)
  simp only [Fintype.piFinset_univ, card_univ] at h
  have hq : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hh := (div_le_iff₀ (pow_pos hq 2)).mp h
  have hid : (F.totalDegree : ℚ≥0) / Fintype.card K * Fintype.card K ^ 2 =
      F.totalDegree * Fintype.card K := by
    field_simp <;> ring
  rw [hid] at hh
  exact_mod_cast hh

theorem plane_totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (F : MvPolynomial (Fin 2) R) :
    (map f F).totalDegree ≤ F.totalDegree := by
  apply Finset.sup_le
  intro s hs
  exact Finset.le_sup (f := fun s => s.sum fun _ a => a) (support_map_subset f F hs)

theorem plane_residue_zeros_card_le (F : MvPolynomial (Fin 2) ℤ)
    (p : ℕ) [Fact p.Prime]
    (hF : map (Int.castRingHom (ZMod p)) F ≠ 0) :
    (univ.filter fun x : Fin 2 → ZMod p =>
      eval x (map (Int.castRingHom (ZMod p)) F) = 0).card ≤ F.totalDegree * p := by
  have h := plane_field_zeros_card_le (map (Int.castRingHom (ZMod p)) F) hF
  rw [ZMod.card] at h
  convert h.trans (Nat.mul_le_mul_right p (plane_totalDegree_map_le _ F)) using 1
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]

theorem integer_curve_residue_classes_card_le {κ : Type*} [Fintype κ]
    (F : MvPolynomial (Fin 2) ℤ) (p : ℕ) (hp : p.Prime)
    (hF : map (Int.castRingHom (ZMod p)) F ≠ 0)
    (x : κ → Fin 2 → ℤ) (hroot : ∀ i, eval (x i) F = 0) :
    (univ.image fun i : κ => fun j : Fin 2 => (x i j : ZMod p)).card ≤
      F.totalDegree * p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  apply (card_le_card ?_).trans (plane_residue_zeros_card_le F p hF)
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  simpa [hroot i, Function.comp_def] using (eval₂_comp (Int.castRingHom (ZMod p)) (x i) F).symm

end
end Erdos421
