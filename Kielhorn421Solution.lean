module

public import Erdos421.SourceConclusion
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# Erdős Problem 421: conditional formalization of Kielhorn's July 10, 2026 proof

The two explicit hypotheses below state the analytic inputs that were not
formalized in the September 12, 2026 deposit. No claim of unconditional
mechanical verification of these inputs is made. They are hypotheses, not
custom axioms. This challenge contains the precise independently auditable
statement, with no imports from the proof project.

Source: https://doi.org/10.5281/zenodo.21287065
Formalization deposit: https://doi.org/10.5281/zenodo.22730203
-/

namespace Kielhorn421
open Filter Topology Finset MvPolynomial

/-- Count positive integers in the set up to and including N. -/
noncomputable def countingFunction (A : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n ∈ A)).card

/-- Natural density one along integer cutoffs. -/
def DensityOne (A : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ => (countingFunction A N : ℝ) / (N : ℝ)) atTop (𝓝 1)

/-- Erdős and Graham's problem: a positive increasing sequence of density
one with all inclusive products of finite consecutive blocks distinct. -/
def MainStatement : Prop :=
  ∃ d : ℕ → ℕ, StrictMono d ∧ 1 ≤ d 0 ∧ DensityOne (Set.range d) ∧
    {uv : ℕ × ℕ | uv.1 ≤ uv.2}.InjOn
      (fun uv => ∏ i ∈ Finset.Icc uv.1 uv.2, d i)

/-- No prime strictly between n and n+n^θ. -/
def openPrimeExceptional (θ : ℝ) (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < (n : ℝ) + (n : ℝ) ^ θ

/-- The exceptional integers strictly between N and 2N. -/
noncomputable def jiaOpenExceptions (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioo N (2 * N)).filter (openPrimeExceptional θ)

/-- Unformalized literature input: the prime-existence consequence of
C. Jia, Almost all short intervals containing prime numbers, Acta Arith.
76 (1996), 21–84, DOI 10.4064/aa-76-1-21-84. -/
def JiaShortIntervalBound : Prop :=
  ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ C : ℝ, 0 < C ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ((jiaOpenExceptions (1 / 20 + δ) N).card : ℝ) ≤
          C * (N : ℝ) * (Real.log N) ^ (-B)

/-- Integer points on a rational plane curve in the box [-N,N]^2. -/
noncomputable def planeIntPoints (P : MvPolynomial (Fin 2) ℚ) (N : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Icc (-(N : ℤ)) N).product (Icc (-(N : ℤ)) N)).filter
    (fun xy => eval ![(xy.1 : ℚ), (xy.2 : ℚ)] P = 0)

/-- Unformalized literature input: plane case of Castryck, Cluckers,
Dittmann and Nguyen, Theorem 3, Algebra & Number Theory 14 (2020),
2261–2294, DOI 10.2140/ant.2020.14.2261, for N ≥ 2. -/
def CCDNPlaneBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : MvPolynomial (Fin 2) ℚ, Irreducible P →
    ∀ N : ℕ, 2 ≤ N →
      ((planeIntPoints P N).card : ℝ) ≤
        C * (P.totalDegree : ℝ) ^ (3 : ℕ) * (N : ℝ) ^ (1 / (P.totalDegree : ℝ)) *
          (Real.log N + P.totalDegree)

/-- The precise conditional implication established by the September Lean
development. The two analytic theorems are material hypotheses. -/
theorem main_of_cited_analytic_inputs
    (hJ : JiaShortIntervalBound) (hCCDN : CCDNPlaneBound) : MainStatement := by
  exact Erdos421.main_of_cited_analytic_inputs hJ hCCDN

end Kielhorn421
