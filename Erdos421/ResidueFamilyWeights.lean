module

public import Erdos421.HilbertWeights


@[expose] public section

/-! Degree weights for a finite family of residue classes. A class of
multiplicity μ contributes at most μ generators at each weight. The total
multiplicity therefore governs determinant divisibility. -/

namespace Erdos421
noncomputable section
open Finset Matrix

theorem residue_family_weight_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : κ → ℕ) (N : ℕ) (hμ : 0 < ∑ k, μ k)
    (f : ι → (Σ k : κ, Fin (μ k)) × Fin N) (hf : Function.Injective f) :
    (Fintype.card ι) ^ 2 ≤
      2 * (∑ k, μ k) * (∑ i, ((f i).2.val + (f i).1.2.val)) +
      3 * (∑ k, μ k) * Fintype.card ι := by
  classical
  let β := Σ k : κ, Fin (μ k)
  let d := Fintype.card β
  let r : ι → ℕ := fun i => (Fintype.equivFin β (f i).1).val
  have hd : d = ∑ k, μ k := by simp [d, β, Fintype.card_sigma]
  have h := bounded_weight_sum_lower_bound
    (fun i => (f i).2.val + (f i).1.2.val) r d (by simpa only [hd] using hμ)
    (fun i => (Fintype.equivFin β (f i).1).isLt) (by
      intro i j hij
      apply hf
      have hfirst : (f i).1 = (f j).1 :=
        (Fintype.equivFin β).injective (Fin.ext (congrArg Prod.snd hij))
      apply Prod.ext hfirst
      apply Fin.ext
      have hw := congrArg Prod.fst hij
      change (f i).2.val + (f i).1.2.val = (f j).2.val + (f j).1.2.val at hw
      rw [hfirst] at hw
      omega)
  simpa only [hd] using h

theorem residue_family_generator_divisibility {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : κ → ℕ) (N : ℕ) (hμ : 0 < ∑ k, μ k)
    (A : Matrix ι ((Σ k : κ, Fin (μ k)) × Fin N) R)
    (B : Matrix ((Σ k : κ, Fin (μ k)) × Fin N) ι R) (p : R)
    (hcol : ∀ i uv, p ^ (uv.2.val + uv.1.2.val) ∣ A i uv)
    (E : ℕ) (hE : 2 * (∑ k, μ k) * E + 3 * (∑ k, μ k) * Fintype.card ι ≤
      (Fintype.card ι) ^ 2) : p ^ E ∣ (A * B).det := by
  apply determinant_weighted_generators A B p (fun uv => uv.2.val + uv.1.2.val) E hcol
  intro f hf
  have h := residue_family_weight_lower_bound μ N hμ f hf
  nlinarith

end
end Erdos421
