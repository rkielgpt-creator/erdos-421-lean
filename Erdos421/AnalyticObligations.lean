module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic


@[expose] public section

/-!
Intermediate analytic propositions. JiaSourceReduction and CCDNReduction
derive them from explicit cited-source inputs. Those inputs are still unproved.
These are definitions of propositions, not axioms or replacements for proofs.
-/

namespace Erdos421
open Polynomial

def Exceptional (θ : ℝ) (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ θ

noncomputable def exceptionalNumbers (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (Exceptional θ)

noncomputable def exceptionalCount (θ : ℝ) (N : ℕ) : ℕ :=
  (exceptionalNumbers θ N).card

/-- The global discrete consequence of Jia used in the manuscript.
Derived conditionally in JiaSourceReduction; not proved unconditionally. -/
def JiaBound (θ : ℝ) : Prop :=
  ∃ B₀ C : ℝ, 10 < B₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N →
      (exceptionalCount θ N : ℝ) ≤ C * (N : ℝ) * (Real.log N) ^ (-B₀)

noncomputable def curvePointCount (F G : ℤ[X]) (N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 0 N).product (Finset.Icc 0 N)).filter
    (fun xy => F.eval (xy.1 : ℤ) = G.eval (xy.2 : ℤ))).card

/-- The separated-variable estimate derived from CCDN in Lemma 20.
    Derived conditionally in CCDNReduction; not proved unconditionally.
    The constant is uniform in the polynomial coefficients and degrees. -/
def CollisionCurveBound (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∀ F G : ℤ[X], 2 ≤ G.natDegree → G.natDegree < F.natDegree →
    (F.natDegree : ℝ) ≤ 2 * (N : ℝ) ^ θ →
    (curvePointCount F G N : ℝ) ≤ C *
      ((F.natDegree : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N + 1) +
        (F.natDegree : ℝ) ^ (5 : ℕ) * (N : ℝ) ^ (1 / (F.natDegree : ℝ)))

end Erdos421
