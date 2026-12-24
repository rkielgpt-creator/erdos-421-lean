module

public import Erdos421.Enumeration
public import Erdos421.Scales
public import Erdos421.AnalyticObligations


@[expose] public section

namespace Erdos421
open Filter

/-- The density claim for the manuscript's actual sweep. `DensityConclusion`
proves it conditional on two analytic inputs. No unconditional proof is supplied;
the analytic obligation definitions are not axioms. -/
def ManuscriptDensity : Prop :=
  ∀ᶠ n₀ : ℕ in atTop, n₀.Prime → DensityOne (sweepFinal (manuscriptParameters n₀))

/-- An unconditional verified result about the concrete construction: at every
sufficiently large prime cutoff, its final set has no separated block collision.
This theorem makes no density assertion. -/
theorem eventually_manuscript_no_block_collision :
    ∃ N₀ : ℕ, ∀ n₀ : ℕ, N₀ ≤ n₀ → n₀.Prime →
      ∀ B₁ B₂ : Finset ℕ,
        IsBlock (sweepFinal (manuscriptParameters n₀)) B₁ →
        IsBlock (sweepFinal (manuscriptParameters n₀)) B₂ →
        Below B₁ B₂ → product B₁ ≠ product B₂ := by
  obtain ⟨N₀, _, hN₀⟩ := eventually_manuscript_localScales
  refine ⟨N₀, ?_⟩
  intro n₀ hn₀ hp B₁ B₂ hB₁ hB₂ hbelow
  exact sweepFinal_no_block_collision _ (hN₀ n₀ hn₀ hp) hB₁ hB₂ hbelow

/-- The checked final implication. To finish Theorem 1, prove `ManuscriptDensity`
and apply this theorem. The hypothesis is not discharged here. -/
theorem main_of_manuscript_density (hdensity : ManuscriptDensity) : MainStatement := by
  obtain ⟨N₀, _, hN₀⟩ := eventually_manuscript_localScales
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hdensity
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (max N₀ M₀)
  have hpN := le_trans (le_max_left _ _) hpbound
  have hpM := le_trans (le_max_right _ _) hpbound
  exact main_of_sweep_density (manuscriptParameters p) (hN₀ p hpN hp) (hM₀ p hpM hp)

end Erdos421
