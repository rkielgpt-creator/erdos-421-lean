# Lean 4 formalization of *Distinct consecutive products in a density-one set via prime-gap deletions*

This directory contains a Lean 4 / Mathlib formalization of the proof of Theorem 1 of the paper
*Distinct consecutive products in a density-one set via prime-gap deletions* (Erdős Problem 421).
The development formalizes the deletion construction and proves the structural and counting results
needed for Theorem 1, including the final elimination of collisions. The proofs are checked by the
Lean kernel. It fixes one admissible parameter value and uses the sufficient replacement estimates
and arguments documented in the supplement; it does not formalize every displayed intermediate
estimate in the paper verbatim. The two results that the paper cites from the literature, the affine-curve estimate
of Castryck, Cluckers, Dittmann and Nguyen (Theorem 19) and Jia's theorem on primes in almost all short
intervals (Theorem 21), are not formalized. They enter the final theorem as explicit hypotheses.

The accompanying document `Erdos421_lean_supplement.pdf` states the formal theorem and its hypotheses,
gives a lemma-by-lemma correspondence with the paper, documents the differences between the formal proof
and the text, and describes the verification procedure. `CORRESPONDENCE.md` contains the
correspondence table in plain text.

## Main theorem

`Erdos421/SourceConclusion.lean`:

```lean
theorem main_of_cited_analytic_inputs
    (hJ : JiaShortIntervalBound) (hCCDN : CCDNPlaneBound) : MainStatement
```

`Erdos421/Statement.lean`:

```lean
def MainStatement : Prop :=
  ∃ d : ℕ → ℕ, StrictMono d ∧ 1 ≤ d 0 ∧ DensityOne (Set.range d) ∧
    {uv : ℕ × ℕ | uv.1 ≤ uv.2}.InjOn
      (fun uv => ∏ i ∈ Finset.Icc uv.1 uv.2, d i)
```

`DensityOne A` states that `#(A ∩ [1, N]) / N → 1` as `N → ∞`. `MainStatement` is therefore the
statement of Theorem 1 with the sequence indexed from `0`: a strictly increasing sequence of positive
integers whose range has natural density one and whose inclusive consecutive products
`d u · d (u+1) ⋯ d v` (`u ≤ v`) are pairwise distinct.

The two hypotheses are definitions of propositions, not axioms and not theorems of the development:

* `JiaShortIntervalBound` (`Erdos421/JiaSourceReduction.lean`): for every sufficiently large `B` and
  every sufficiently small `δ > 0` (depending on `B`), all but `O(N (log N)^(-B))` integers
  `n ∈ (N, 2N)` have a prime in `(n, n + n^(1/20+δ))`, for all large `N`. This is the prime-existence
  consequence of Jia's theorem, as quoted in Section 5 of the paper.
* `CCDNPlaneBound` (`Erdos421/PlanePointCounts.lean`): there is a constant `C` such that for every
  polynomial `P ∈ ℚ[X, Y]` irreducible over `ℚ` and every integer `N ≥ 2`, the number of integer zeros
  of `P` in `[-N, N]²` is at most `C d³ N^(1/d) (log N + d)`, where `d` is the total degree of `P`.
  This is the case `n = 2` of Theorem 19 of the paper, at integer radii.

All remaining steps needed for this formal implication are proved. In particular the absence of collisions in the constructed
set is proved without either hypothesis:

```lean
theorem eventually_manuscript_no_block_collision :
    ∃ N₀ : ℕ, ∀ n₀ : ℕ, N₀ ≤ n₀ → n₀.Prime →
      ∀ B₁ B₂ : Finset ℕ,
        IsBlock (sweepFinal (manuscriptParameters n₀)) B₁ →
        IsBlock (sweepFinal (manuscriptParameters n₀)) B₂ →
        Below B₁ B₂ → product B₁ ≠ product B₂
```

(`Erdos421/Paper.lean`). The two hypotheses are used only for the density-one conclusion
(`density_of_cited_analytic_inputs`, `Erdos421/SourceConclusion.lean`).

## Reproducing the check

The project pins Lean `leanprover/lean4:v4.19.0` (`lean-toolchain`) and Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b` (`lake-manifest.json`, `lakefile.lean`).

```bash
lake exe cache get      # Mathlib build cache
lake build              # compiles the 142 library modules and the root module (143 total)
lake env lean Audit.lean
```

`Audit.lean` runs `Lean.collectAxioms` on every public theorem of the library (927 declarations) and
fails unless each depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
The one private lemma (`cancellation_ordered` in `Cancellation`) is covered through
`cancellation_to_disjoint`.
On success it prints `AUDIT PASS: 927 public theorems; only standard Lean axioms.`

An equivalent check that elaborates every module in a fresh process with Lean's unmodified frontend
and kernel at trust level 0 (`autoImplicit := false`), in dependency order, followed by the same audit:

```bash
python3 verify.py       # or: lake run verify
```

The revised drivers report success as:

```text
PASS: all included modules and the axiom audit passed; main theorem verified conditional on JiaShortIntervalBound and CCDNPlaneBound.
```

`verification.log` is the author's original supplied log, preserved byte for byte. Its final phrase
"the main theorem is still unproved" is obsolete status wording: the theorem is proved conditional on
the two stated inputs. A new `python3 verify.py` run replaces that log and uses the corrected message.

`../VERIFICATION.txt` contains the completed independent check of the original submission: all 143
source modules passed, and every one of the 927 public theorems passed the axiom audit. In that
environment the combined audit did not finish; the full set of identical checks was completed in 141
batches. The report includes the logs, batch exit statuses, and the runner used. Its execution paths
describe that verification environment. The current revision changes documentation and driver status
reporting; every proof source and `Audit.lean` is byte-identical to the independently checked version.

The sources contain no `sorry`, no `axiom` declarations, no `native_decide`, and no `unsafe` or
`implemented_by` declarations. The only non-default option is a raised `maxHeartbeats` in five modules.
The `unsafe` annotation on the `checkModule` script in `lakefile.lean` enables runtime initializers for
the Lake driver and is not part of any proof.

## Layout

All declarations live in the namespace `Erdos421`. The library has 142 modules in `Erdos421/`, the root
module `Erdos421.lean`, and `Audit.lean`.

### The proof of Theorem 1 (59 modules)

The transitive project import closure of `SourceConclusion.lean`, including that module itself,
consists of these 59 modules:

`AnalyticObligations`, `BinarySurplus`, `BlockRegions`, `BlockSurplus`, `BufferedPrimeAccounting`,
`CCDNReduction`, `CCDNUniformDegree`, `Cancellation`, `CertificateCover`, `CertificateMajorant`,
`CertificateShapes`, `CertificateStructure`, `Closure`, `Core`, `CurveAsymptotics`, `CurveCounts`,
`CurveDegreeEndpoints`, `DeletedMass`, `DensityConclusion`, `DyadicDensity`, `ElementaryAsymptotics`,
`ElementaryCounts`, `Enumeration`, `FinalCollisions`, `GapFamilies`, `JiaDyadicReduction`, `JiaRate`,
`JiaSourceReduction`, `Localization`, `LongGapEstimates`, `LongGapLimits`, `LongGaps`, `NoLine`,
`OneRegion`, `Paper`, `PermanentRegions`, `PinnedCounts`, `PlaneDegree`, `PlaneFactors`, `PlaneNoLine`,
`PlanePointCounts`, `PolynomialForms`, `PrimaryBootstrap`, `PrimaryLocations`, `PrimarySelections`,
`PrimeAccounting`, `PrimeSupply`, `RegionSeparation`, `Regions`, `ScaleBound`, `ScaleEstimates`,
`Scales`, `SelectionCounts`, `SmallBlockCounts`, `SourceConclusion`, `Stability`, `Statement`, `Sweep`,
`UniformLocalization`.

Reading order for the construction: `Core` (products, blocks), `Regions` (prime gaps and regions),
`Closure` (local closure), `Sweep` (the deletion algorithm and the final kept set `sweepFinal`),
`Scales` (the concrete scales `ℓ`, `Λ`, `W` with `ε = 1/1000`), `FinalCollisions` (collision
elimination), `Paper`, `DensityConclusion`, `SourceConclusion`.

### Further verified material (83 modules)

The remaining modules contain verified results in the direction of the two hypotheses. None of them is
imported by the proof of Theorem 1, and none of them proves `JiaShortIntervalBound` or
`CCDNPlaneBound`; the final theorem keeps both as hypotheses.

* Determinant method and plane-curve geometry: `AuxiliaryCoverPointCount`, `BivariateDegreeBounds`,
  `DeterminantBounds`, `DeterminantInterpolation`, `DeterminantKernel`, `GlobalCurveDeterminant`,
  `HilbertWeights`, `IntegerImplicitFunction`, `IntersectionNormDegree`, `LocalAuxiliaryCover`,
  `LocalDeterminants`, `LocalOrderDeterminants`, `LocalResidueGenerators`, `MonicCurveIntersection`,
  `MonicLocalDeterminants`, `NilpotentBivariateGenerators`, `NilpotentPolynomialLifting`,
  `PlaneCoordinatePreparation`, `PlaneDerivatives`, `PlaneHilbertFunction`, `PlaneIntersectionBound`,
  `PlaneLeadingDirection`, `PlaneLocalCoordinates`, `PlaneLocalDeterminants`, `PlaneLocalOrder`,
  `PlaneMultiplicityDeterminants`, `PlanePointMultiplicity`, `PlanePolynomialEquivalence`,
  `PlaneResidueClasses`, `PlaneShear`, `PlaneSingularPoints`, `ResidueDeterminantExponent`,
  `ResidueFamilyDeterminants`, `ResidueFamilyWeights`, `ResidueMultiplicityCount`,
  `SmoothLocalDeterminants`, `StandardMonomialAuxiliary`, `WeightedResidueEstimate`.
* Prime sums and global arithmetic (Chebyshev's bound, Mertens' first theorem, prime tails):
  `BadPrimeWeight`, `GlobalDivisorBound`, `GlobalPrimeSum`, `MertensFirst`, `PrimeLogSums`,
  `PrimePowerCorrection`, `PrimePowerLocalDeterminants`, `PrimeTailEstimate`.
* Integer kernel lattices and the Bombieri–Vaaler small-vector reduction: `BombieriVaalerNullityOne`,
  `BombieriVaalerReduction`, `ComplementaryGramDeterminants`, `EuclideanKernelLattice`,
  `GramMatrixAlgebra`, `IntegerColumnLattice`, `IntegerKernelDeterminant`, `IntegerKernelGram`,
  `IntegerKernelRetraction`, `IntegerKernelSplitting`, `IntegerMatrixNormalization`,
  `KernelCoordinates`, `KernelMinkowski`, `LatticeGramCovolume`, `MaximalMinorGCD`, `RealKernelBasis`.
* Buchstab's function (construction, differential equation, uniqueness, and the three bounds of Jia's
  Lemma 20 with exact rational certificates) and finite Buchstab sieve identities: `BuchstabBounds`,
  `BuchstabCertifiedValues`, `BuchstabCofactors`, `BuchstabConstruction`, `BuchstabDifferential`,
  `BuchstabFirstNumerics`, `BuchstabGridData0`–`BuchstabGridData3`, `BuchstabGridSums`,
  `BuchstabIntegralEstimates`, `BuchstabLogEndpoints`, `BuchstabLowerBound`, `BuchstabPrimeSieve`,
  `BuchstabSharpBounds`, `BuchstabSieve`, `BuchstabUniqueness`, `BuchstabUpperBound`.
* Parametric forms of two auxiliary estimates: `AffineFactors`, `Estimates`.

Section 6 of the supplement lists the results contained in these modules and the hypotheses that
their frontier theorems still carry.

## Parameters and conventions

* The construction is instantiated with `ε = 1/1000`, so `θ = 101/1000`, `ℓ(n) = 2 n^θ`,
  `Λ(n) = 4000 (log n)² / log 2` and `W(n) = ℓ(n) + 10 Λ(n)` (`Erdos421/Scales.lean`). Theorem 1 is an
  existence statement, and this admissible value suffices for it.
* `sweepFinal (manuscriptParameters n₀)` is the set `A` of the paper for the prime cutoff `n₀`.
  `eventually_manuscript_localScales` shows that every sufficiently large prime `n₀` satisfies the
  elementary conditions on the scales that the structural proofs use (`LocalScales`).
* Density is taken along integer cutoffs, counting the integers in `[1, N]`, as in Section 1 of the
  paper.

## Source manuscript

The formalization refers to the version of the paper with the following hash.

| File | SHA-256 |
|---|---|
| `Erdos421_submission_named.pdf` | `73864de6837128a295fd4ba868e6adf679e861d4e0d38a9f311e2f2e30fcae8a` |

The manuscript's LaTeX source was not supplied and is not included. The supplement's LaTeX source
is included in the parent directory.

`SHA256SUMS` lists every packaged file in this project directory except the checksum file itself.
`../SHA256SUMS` covers the complete submission set, including both PDFs, the supplement source,
the project, the verification report, and the change log; it excludes only itself. From the submission
root, run `sha256sum -c SHA256SUMS` to check the delivered files before rebuilding or rerunning the
verification, which can replace `verification.log`.
