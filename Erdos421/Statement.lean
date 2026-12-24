module

public import Erdos421.Cancellation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

namespace Erdos421
open Filter Topology

noncomputable def countingFunction (A : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n ∈ A)).card

/-- Density along integer cutoffs, counting positive integers in [1,N]. -/
def DensityOne (A : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ => (countingFunction A N : ℝ) / (N : ℝ)) atTop (𝓝 1)

/-- The manuscript's main claim. This is a definition of the goal, not a theorem. -/
def MainStatement : Prop :=
  ∃ d : ℕ → ℕ, StrictMono d ∧ 1 ≤ d 0 ∧ DensityOne (Set.range d) ∧
    {uv : ℕ × ℕ | uv.1 ≤ uv.2}.InjOn
      (fun uv => ∏ i ∈ Finset.Icc uv.1 uv.2, d i)

/-- A checked final reduction. Its density and no-collision hypotheses still need proofs. -/
theorem main_of_sequence (d : ℕ → ℕ) (hmono : StrictMono d)
    (hmin : 2 ≤ d 0) (hdensity : DensityOne (Set.range d))
    (hfree : NoDisjointCollisions d) : MainStatement := by
  refine ⟨d, hmono, by omega, hdensity, ?_⟩
  exact consecutive_products_injective
    (fun i => hmin.trans (hmono.monotone (Nat.zero_le i))) hfree

end Erdos421
