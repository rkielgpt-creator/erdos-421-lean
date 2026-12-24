module

public import Erdos421.DensityConclusion
public import Erdos421.CCDNReduction
public import Erdos421.JiaSourceReduction


@[expose] public section

namespace Erdos421

/-- The full construction and both source-to-manuscript reductions.
Jia's and CCDN's cited analytic results are explicit hypotheses, not axioms. -/
theorem main_of_cited_analytic_inputs
    (hJ : JiaShortIntervalBound) (hCCDN : CCDNPlaneBound) : MainStatement :=
  main_of_analytic_inputs (jiaBound_of_short_intervals hJ) (collisionCurveBound_of_ccdn hCCDN)

theorem density_of_cited_analytic_inputs
    (hJ : JiaShortIntervalBound) (hCCDN : CCDNPlaneBound) : ManuscriptDensity :=
  manuscriptDensity_of_analytic_inputs
    (jiaBound_of_short_intervals hJ) (collisionCurveBound_of_ccdn hCCDN)

end Erdos421
