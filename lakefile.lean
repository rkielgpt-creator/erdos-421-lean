import Lake
import Lean
open Lake DSL

package erdos421 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib Erdos421

/-- Check one source using Lean's standard frontend and kernel. -/
@[«script»] unsafe def checkModule : Lake.ScriptFn := fun args => do
  let pkg ← getRootPackage
  Lean.enableInitializersExecution
  Lean.initSearchPath (← Lean.findSysroot) (← getAugmentedLeanPath)
  let [moduleName] := args | return 1
  let rel := moduleName.replace "." "/"
  let file := pkg.dir / (rel ++ ".lean")
  let out := pkg.dir / ".lake/build/lib/lean" / (rel ++ ".olean")
  IO.println s!"CHECK {moduleName}"
  let opts := ({} : Lean.Options).setBool `autoImplicit false
  let (env, ok) ← Lean.Elab.runFrontend (← IO.FS.readFile file) opts
    file.toString moduleName.toName (trustLevel := 0)
  if !ok then
    IO.eprintln s!"FAILED {moduleName}"
    return 1
  if let some parent := out.parent then IO.FS.createDirAll parent
  Lean.writeModule env out
  return 0

/-- Recheck each module in a fresh process to avoid retaining successive frontend
    environments, then audit all public theorems. -/
@[«script»] def verify : Lake.ScriptFn := fun _ => do
  let pkg ← getRootPackage
  let lakeExe := (← Lean.findSysroot) / "bin" / "lake"
  let modules := #[
    "Erdos421.Core",
    "Erdos421.Cancellation",
    "Erdos421.NoLine",
    "Erdos421.BinarySurplus",
    "Erdos421.Estimates",
    "Erdos421.Stability",
    "Erdos421.Statement",
    "Erdos421.AnalyticObligations",
    "Erdos421.Regions",
    "Erdos421.Closure",
    "Erdos421.Sweep",
    "Erdos421.FinalCollisions",
    "Erdos421.Enumeration",
    "Erdos421.Scales",
    "Erdos421.Paper",
    "Erdos421.PermanentRegions",
    "Erdos421.BlockRegions",
    "Erdos421.BlockSurplus",
    "Erdos421.PrimeAccounting",
    "Erdos421.LongGaps",
    "Erdos421.LongGapEstimates",
    "Erdos421.LongGapLimits",
    "Erdos421.GapFamilies",
    "Erdos421.PrimarySelections",
    "Erdos421.PrimaryLocations",
    "Erdos421.BufferedPrimeAccounting",
    "Erdos421.DyadicDensity",
    "Erdos421.PrimeSupply",
    "Erdos421.Localization",
    "Erdos421.AffineFactors",
    "Erdos421.ScaleEstimates",
    "Erdos421.UniformLocalization",
    "Erdos421.CertificateStructure",
    "Erdos421.ScaleBound",
    "Erdos421.RegionSeparation",
    "Erdos421.OneRegion",
    "Erdos421.PolynomialForms",
    "Erdos421.CertificateShapes",
    "Erdos421.ElementaryCounts",
    "Erdos421.PinnedCounts",
    "Erdos421.CurveCounts",
    "Erdos421.SmallBlockCounts",
    "Erdos421.CertificateCover",
    "Erdos421.SelectionCounts",
    "Erdos421.CurveAsymptotics",
    "Erdos421.ElementaryAsymptotics",
    "Erdos421.CertificateMajorant",
    "Erdos421.DeletedMass",
    "Erdos421.PrimaryBootstrap",
    "Erdos421.DensityConclusion",
    "Erdos421.PlaneDegree",
    "Erdos421.PlaneNoLine",
    "Erdos421.PlaneFactors",
    "Erdos421.PlanePointCounts",
    "Erdos421.CurveDegreeEndpoints",
    "Erdos421.CCDNUniformDegree",
    "Erdos421.CCDNReduction",
    "Erdos421.JiaRate",
    "Erdos421.JiaDyadicReduction",
    "Erdos421.JiaSourceReduction",
    "Erdos421.SourceConclusion",
    "Erdos421.DeterminantBounds",
    "Erdos421.DeterminantKernel",
    "Erdos421.DeterminantInterpolation",
    "Erdos421.LocalDeterminants",
    "Erdos421.PlaneHilbertFunction",
    "Erdos421.HilbertWeights",
    "Erdos421.StandardMonomialAuxiliary",
    "Erdos421.IntegerImplicitFunction",
    "Erdos421.SmoothLocalDeterminants",
    "Erdos421.MonicLocalDeterminants",
    "Erdos421.PrimePowerLocalDeterminants",
    "Erdos421.PlaneLocalDeterminants",
    "Erdos421.PlaneResidueClasses",
    "Erdos421.LocalAuxiliaryCover",
    "Erdos421.BivariateDegreeBounds",
    "Erdos421.IntersectionNormDegree",
    "Erdos421.MonicCurveIntersection",
    "Erdos421.PlanePolynomialEquivalence",
    "Erdos421.PlaneShear",
    "Erdos421.PlaneLeadingDirection",
    "Erdos421.PlaneCoordinatePreparation",
    "Erdos421.PlaneIntersectionBound",
    "Erdos421.AuxiliaryCoverPointCount",
    "Erdos421.PlaneDerivatives",
    "Erdos421.PlaneSingularPoints",
    "Erdos421.PrimeLogSums",
    "Erdos421.PrimePowerCorrection",
    "Erdos421.MertensFirst",
    "Erdos421.PrimeTailEstimate",
    "Erdos421.GlobalPrimeSum",
    "Erdos421.GlobalDivisorBound",
    "Erdos421.BadPrimeWeight",
    "Erdos421.NilpotentPolynomialLifting",
    "Erdos421.NilpotentBivariateGenerators",
    "Erdos421.LocalOrderDeterminants",
    "Erdos421.PlaneLocalOrder",
    "Erdos421.PlaneLocalCoordinates",
    "Erdos421.PlaneMultiplicityDeterminants",
    "Erdos421.ResidueFamilyWeights",
    "Erdos421.LocalResidueGenerators",
    "Erdos421.ResidueFamilyDeterminants",
    "Erdos421.ResidueMultiplicityCount",
    "Erdos421.ResidueDeterminantExponent",
    "Erdos421.GlobalCurveDeterminant",
    "Erdos421.PlanePointMultiplicity",
    "Erdos421.WeightedResidueEstimate",
    "Erdos421.BuchstabConstruction",
    "Erdos421.BuchstabSieve",
    "Erdos421.BuchstabBounds",
    "Erdos421.BuchstabCofactors",
    "Erdos421.BuchstabPrimeSieve",
    "Erdos421.BuchstabDifferential",
    "Erdos421.BuchstabFirstNumerics",
    "Erdos421.BuchstabUpperBound",
    "Erdos421.BuchstabIntegralEstimates",
    "Erdos421.BuchstabGridData0",
    "Erdos421.BuchstabGridData1",
    "Erdos421.BuchstabGridData2",
    "Erdos421.BuchstabGridData3",
    "Erdos421.BuchstabLogEndpoints",
    "Erdos421.BuchstabGridSums",
    "Erdos421.BuchstabCertifiedValues",
    "Erdos421.BuchstabLowerBound",
    "Erdos421.BuchstabSharpBounds",
    "Erdos421.BuchstabUniqueness",
    "Erdos421.GramMatrixAlgebra",
    "Erdos421.LatticeGramCovolume",
    "Erdos421.MaximalMinorGCD",
    "Erdos421.ComplementaryGramDeterminants",
    "Erdos421.IntegerColumnLattice",
    "Erdos421.IntegerMatrixNormalization",
    "Erdos421.IntegerKernelSplitting",
    "Erdos421.IntegerKernelGram",
    "Erdos421.IntegerKernelDeterminant",
    "Erdos421.IntegerKernelRetraction",
    "Erdos421.BombieriVaalerNullityOne",
    "Erdos421.KernelCoordinates",
    "Erdos421.RealKernelBasis",
    "Erdos421.EuclideanKernelLattice",
    "Erdos421.KernelMinkowski",
    "Erdos421.BombieriVaalerReduction",
    "Erdos421",
    "Audit"
  ]
  for moduleName in modules do
    let result ← IO.Process.output {
      cmd := lakeExe.toString
      args := #["-d", pkg.dir.toString, "run", "checkModule", moduleName]
    }
    IO.print result.stdout
    (← IO.getStdout).flush
    IO.eprint result.stderr
    (← IO.getStderr).flush
    if result.exitCode != 0 then
      IO.eprintln s!"FAILED {moduleName}: exit code {result.exitCode}"
      return result.exitCode
  IO.println "PASS: all included modules and the axiom audit passed; main theorem verified conditional on JiaShortIntervalBound and CCDNPlaneBound."
  return 0
