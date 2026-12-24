# Correspondence between the paper and the Lean development

All declarations are in the namespace `Erdos421`; module names refer to files in `Erdos421/`.
Equation and lemma numbers refer to the paper. Where a lemma is proved in several forms (for the
final set, for a current state, or for an actual certificate), the principal declarations are listed.
This is a map of proof roles, not a claim that every displayed estimate has an identical Lean
statement. Read the documented replacements below together with the table.

## Statement and parameters

| Paper | Lean | Module |
|---|---|---|
| Theorem 1 (statement) | `MainStatement`, `DensityOne`, `countingFunction` | `Statement` |
| Theorem 1, conditional on CCDN and Jia as quoted in Section 5 | `main_of_cited_analytic_inputs`, `density_of_cited_analytic_inputs` | `SourceConclusion` |
| Theorem 1 from the form of (5.3) at exponent `1/16`, and (5.2) | `main_of_analytic_inputs`, `manuscriptDensity_of_analytic_inputs` | `DensityConclusion` |
| Theorem 1 from density of the sweep | `main_of_manuscript_density`, `ManuscriptDensity` | `Paper` |
| Enumeration of a density-one set as `d₁ < d₂ < ⋯` | `main_of_sweep_density`, `densityOne_infinite`, `sequence_interval_is_block`, `sequence_interval_product` | `Enumeration` |
| Reduction to a sequence with no separated collisions | `main_of_sequence`, `NoDisjointCollisions` | `Statement`, `Cancellation` |
| (1.2): `ε`, `θ`, `ℓ`, `L`, `Λ`, `W` | `manuscriptTheta` (`= 101/1000`), `ellReal`, `lambdaReal`, `windowReal`, `manuscriptParameters`, `manuscriptTheta_range` | `Scales` |
| Elementary requirements on `n₀` (`W(n) < n/2000`, monotonicity of `u ↦ u − W(u)`, `n₀` prime, `n₀ ≥ 3`) | `LocalScales`, `eventually_manuscript_localScales` | `Sweep`, `Scales` |

## Section 2: the construction

| Paper | Lean | Module |
|---|---|---|
| Ordinary prime gap `(p, p')`, width, long/short | `PrimeGap`, `PrimeGap.Contains`, `PrimeGap.width`; long: `gapScale G.left ≤ G.width` | `Regions`, `Sweep` |
| Region with kept-prime endpoints; deleted set as a union of regions | `PrimeRegion`, `PrimeRegion.Contains`, `regionKept`, `listKept`, `EndpointsKept` | `Regions`, `Closure` |
| Block, span | `IsBlock`, `Below`, `product` | `Core` |
| Intact gap | `PrimeGap.Intact` | `Regions` |
| Kept separation, closed configuration | `Separated`, `Closed` | `Closure` |
| Local closure (merge tests, convex hull) | `PrimeRegion.hull`, `insertRight` | `Closure` |
| Two-sided closure reduces to the left test in a sweep | `old_regions_before_new_gap` | `Closure` |
| Certificate type (i) | `CertificateTypeOne`, `OrdinaryInterval` | `Sweep` |
| Certificate type (ii) | `CertificateTypeTwo` | `Sweep` |
| Certificate `(2.2)` with `B₂ = [c, t]` | `SweepCertificate` | `Sweep` |
| Automatic long-gap deletion and certificate deletion at stage `t` | `Eligible`, `eligible_unique`, `sweepStep` | `Sweep` |
| Steps 0 and 1; current sets `A_t`; final set `A` | `sweepStates`, `sweepKept`, `sweepFinal`, `finalKept` | `Sweep`, `Stability` |
| Automatic deletion happens at `t = p + 1` and is exhaustive | `automatic_first_index`, `long_gap_not_intact_after_visit`, `final_intact_gap_short` | `Sweep` |
| Primary gaps, associated locations, `H(Y)` | `primaryEventsThrough`, `primaryCount`, `associatedLocation`, `primaryGapsBefore`, `primaryTimes` | `PrimaryLocations`, `PrimarySelections`, `PrimeAccounting` |
| Connector intervals | `newConnectorPoints`, `insertRight_new_deletion` | `DeletedMass`, `Closure` |
| Lemma 2 (i), (ii) | `sweepStates_invariants`, `sweepStates_endpoints_kept`, `closed_endpoints_kept`, `intact_gap_endpoints`, `region_covers_gap_of_meets`, `gap_all_or_nothing`, `primes_not_consecutive` | `Sweep`, `Closure`, `Regions` |
| Lemma 2 (iii) | `region_endpoints_in_block`, `deleted_region_contained` | `Regions`, `Core` |
| Lemma 3 (closure) | `insertRight_closed`, `sweepStep_closed` | `Closure`, `Sweep` |
| Lemma 3 (locality window (2.3)) | `insertRight_locality`, `sweep_new_deletion_lower` | `Closure`, `Sweep` |
| Lemma 4 (connector accounting) | `newly_deleted_primes_uniform_bound`, `deleted_prime_parent_location`, `manuscriptBuffer`, `eventually_manuscriptBuffer_bounds` | `BufferedPrimeAccounting`, `PrimaryLocations`, `ScaleEstimates` |
| Corollary 5 (stability) | `stable_below_cutoff`, `sweep_stability`, `final_block_current`, `final_block_eventually_current` | `Stability`, `Sweep` |
| Lemma 6 (permanence of low regions) | `PermanentRegion`, `low_region_permanent`, `sweep_region_persists`, `low_endpoints_permanent` | `PermanentRegions`, `Stability` |
| Permanent regions are disjoint; regions crossed by a block | `permanent_regions_disjoint`, `permanent_regions_eq_of_common_point`, `Crosses`, `final_block_region_description`, `final_block_hole_union` | `PermanentRegions`, `BlockRegions`, `BlockSurplus` |

## Section 3: structural lemmas

| Paper | Lean | Module |
|---|---|---|
| Lemma 7 (cancellation to disjoint blocks) | `cancellation_to_disjoint`, `consecutive_products_injective`, `no_disjoint_collisions_of_blocks` | `Cancellation`, `Enumeration` |
| Lemma 8 (surplus sign) | `surplus_sign` | `Core` |
| Lemma 9 (upper block) | `upper_has_no_prime`, `upper_span_has_no_kept_prime`, `collision_upper_is_interval`, `collision_upper_in_intact_gap`, `final_upper_block` | `Core`, `Regions`, `FinalCollisions` |
| Lemma 10, first assertion (`P ≤ d/2`) | `prime_crossing` | `Core` |
| Lemma 10 (a) | `prime_free_block_eq_Icc`, `prime_free_block_in_intact_gap`, `final_prime_free_block`, `final_prime_free_block_short` | `Regions`, `FinalCollisions` |
| Lemma 10 (b), (3.3) | `tail_after_last_prime`, `final_prime_crossing_separation`, `final_prime_crossing_strong`; for certificates `certificate_prime_crossing_separation`, `certificate_prime_crossing_strong`, `certificate_max_half_bound` | `FinalCollisions`, `CertificateStructure` |
| Lemma 11 (binary surplus identity (3.4)) | `legendre_two`, `interval_valuation_two`, `valuation_two_prod`, `binary_surplus_identity` | `BinarySurplus` |
| Lemma 11 (bound (3.5)) for actual blocks | `valuationError_interval`, `final_block_valuation_bound`, `final_collision_binary_surplus` | `BlockSurplus` |
| Lemma 12 (scale bound (3.6)) | `collision_scale_bound`, `certificate_scale_bound`, `log_199_over_100_lower` | `ScaleBound` |
| `P_sh(Y)` and Lemma 13 (deleted primes in a shell) | `finalDeletedPrimes`, `newly_deleted_primes_bound`, `deleted_primes_primary_budget`, `final_deleted_primes_primary_budget`, `final_deleted_primes_buffered_bound`, `eventually_deleted_primes_under_seed` | `PrimeAccounting`, `BufferedPrimeAccounting`, `UniformLocalization` |
| Seed bound (3.9) | `BufferedSeed` | `UniformLocalization` |
| Lemma 14 (localization), prime-count bound (3.11) | `collision_lower_card_log_bound` | `Localization` |
| Lemma 14, prime supply replacing (3.13) | `primesUpperHalf`, `prime_supply_cover`, `prime_supply_lower_bound`, `eventually_prime_supply_of_jia` | `PrimeSupply` |
| Lemma 14, conclusion (3.10) | `final_block_prime_supply_bound`, `localization_of_prime_surplus`, `localization_of_buffered_primary_bound`, `eventually_uniform_localization_inequality`, `eventually_localization_under_seed`, `eventually_typeTwo_certificate_localized` | `Localization`, `UniformLocalization`, `CertificateStructure` |
| Lemma 15, separation (3.17) | `permanent_separated_of_left_lt`, `final_block_region_separation_budget` | `RegionSeparation` |
| Lemma 15, `h ≤ 1` and `k ≤ 19 L(N)` (3.14), (3.15) | `certificate_length_by_regions`, `localized_connector_floor`, `localized_certificate_one_region`, `eventually_typeTwo_certificate_one_region` | `OneRegion`, `CertificateShapes` |
| Corollary 16 (a), (b), (c): interval and pinned forms (3.20) | `final_block_no_regions_interval`, `final_block_one_region_runs`, `final_block_one_region_pinned`, `block_shapes_of_one_region`, `one_region_polynomial_certificate` | `BlockRegions`, `CertificateShapes` |
| Curves (3.19) and (3.21) as polynomial identities | `linearProduct`, `lowerOffsets`, `upperOffsets`, `risingProduct`, `interval_product_polynomial_equation`, `pinned_product_polynomial_equation` | `NoLine`, `PolynomialForms` |
| Lemma 17 (ordinary-interval certificates) | `surplus_sign`, `interval_product_start_unique`, `interval_product_polynomial_equation`, `ordinaryInterval_is_block_univ` | `Core`, `PolynomialForms`, `SmallBlockCounts` |

## Sections 4 and 5: curve input and analytic inputs

| Paper | Lean | Module |
|---|---|---|
| Lemma 18 (no affine-line component) | `no_nonvertical_line`, `no_vertical_line`, `no_affine_line`, `collision_polynomial_no_line`; in `ℚ[X, Y]`: `planeCollision_no_affine_factor`, `planeCollision_no_degree_one_factor` | `NoLine`, `PlaneNoLine` |
| Theorem 19 (CCDN, affine curves), plane case | `CCDNPlaneBound`, `planeIntPoints` — hypothesis | `PlanePointCounts` |
| Lemma 20, factorization and degree budget | `planeFactors`, `planeFactors_irreducible`, `planeFactors_zero_cover`, `collision_factor_degree_ge_two`, `collision_factor_degree_sum`, `collision_factor_count`, `planeDegree` | `PlaneFactors`, `PlaneDegree` |
| Lemma 20, endpoint maximum of `d³ N^(1/d)` and `d⁴ N^(1/d)` | `degree_term_le_endpoints`, `eventually_ccdn_cubic_degree_bound`, `ccdn_quartic_degree_bound` | `CurveDegreeEndpoints`, `CCDNUniformDegree` |
| Lemma 20, conclusion (5.2) | `CollisionCurveBound`, `curvePointCount`, `ccdn_per_factor_bound`, `plane_collision_count_of_uniform_factor_bound`, `collisionCurveBound_of_ccdn`, `curvePointCount_eq_planeNatPoints` | `AnalyticObligations`, `CCDNReduction`, `PlanePointCounts` |
| Jia's theorem as quoted in Section 5 | `JiaShortIntervalBound`, `jiaOpenExceptions` — hypothesis | `JiaSourceReduction` |
| Theorem 21, `E(X)` and (5.3) | `Exceptional`, `exceptionalCount`, `JiaBound` | `AnalyticObligations` |
| Theorem 21 from Jia (choice of `B`, `δ`; dyadic summation) | `dyadicExceptions_subset_jiaOpen`, `jiaDyadicBound_of_short_intervals`, `jiaBound_of_short_intervals`, `exceptionalCount_half_recurrence`, `jiaBound_of_dyadic`, `jiaRate` | `JiaSourceReduction`, `JiaDyadicReduction`, `JiaRate` |
| Lemma 22, families `G_N^loc`, `G_N^meet` | `longGapsLocated`, `longGapsMeeting`, `longShellGaps`, `longInteriorShell`, `gapAfter`, `gapsThrough` | `GapFamilies` |
| Lemma 22, prefixes of exceptional integers | `exceptional_of_gap_margin`, `gap_count_from_exceptional_prefixes`, `long_gap_prefix_margin`, `long_gap_prefix_count`, `long_gap_count_scaled` | `LongGaps`, `LongGapEstimates` |
| Lemma 22, (5.4) | `long_gap_count_power_saving`, `long_gap_both_counts_power_saving`, `long_gap_shell_bounds_of_jia` | `LongGapLimits`, `GapFamilies` |
| Lemma 22, (5.5) | `gapMass`, `gap_mass_le_exceptional_add_tails`, `long_gap_mass_from_exceptional`, `long_gap_mass_density_zero_of_jia`, `longInteriorShell_density_zero_of_jia` | `LongGaps`, `LongGapEstimates`, `LongGapLimits`, `GapFamilies` |

## Section 6: counting certificates

| Paper | Lean | Module |
|---|---|---|
| `K`, `T` (6.1) | `logScale`, `runCapReal`, `manuscriptRunConstant`, `manuscript_runCap_eq`; `T = ⌊N^(1/3)⌋` in `certificateCandidates` | `OneRegion`, `CurveAsymptotics`, `CertificateMajorant`, `CertificateCover` |
| Lemma 23, class `C_a` (6.2) | `boundedBlocks`, `smallBlockIntervalCandidates`, `smallBlockIntervalCandidates_card`, `small_block_certificate_mem` | `SmallBlockCounts` |
| Lemma 23, class `C_b` (6.3) | `ordinaryUnitValues`, `ordinaryUnitValues_card`, `ordinary_unit_certificate_mem`, `interval_product_parameter_bounds` | `ElementaryCounts` |
| Lemma 23, class `C_c` (6.4) | `smallPinnedUnitCandidates`, `smallPinnedUnitCandidates_card`, `small_pinned_unit_mem`, `unit_pinned_left_sqrt` | `PinnedCounts`, `ElementaryCounts` |
| Lemma 23, classes `C_d`, `C_g` (6.5), (6.8) | `large_permanent_region_count`, `largePermanentRegions`, `pinnedUnitCandidates`, `pinnedIntervalCandidates`, `large_pinned_unit_budget`, `large_pinned_interval_budget`, `upper_interval_solutions_count` | `PermanentRegions`, `PinnedCounts` |
| Lemma 23, class `C_e`, estimate replacing (6.6) | `ordinaryCurveParameters`, `ordinaryCurveCandidates`, `eventually_ordinaryCurveCandidates_bound`, `ordinary_curve_certificate_mem`, `curveDegreeBudget`, `reciprocal_degree_budget`, `ordinary_curve_budget_power_saving` | `CurveCounts`, `CurveAsymptotics` |
| Lemma 23, class `C_f` (6.7) | `pinnedCurveParameters`, `pinnedCurveCandidates`, `eventually_pinnedCurveCandidates_bound`, `pinned_curve_certificate_mem`, `pinned_curve_budget_power_saving` | `CurveCounts`, `CurveAsymptotics` |
| Lemma 23, exhaustiveness of the classes | `certificateCandidates`, `ordinary_certificate_mem_cover`, `pinned_certificate_mem_cover`, `eventually_short_certificate_cover` | `CertificateCover` |
| Lemma 23, selected gaps counted by the classes | `shortPrimaryEventsThrough`, `short_primary_count_of_cover`, `eventually_short_primary_count_cover`, `certificateCandidates_card_budget`, `primary_shell_count` | `SelectionCounts` |
| Lemma 23, conclusion (6.9) | `certificateMajorant`, `certificateMajorant_seed_power_saving`, `eventually_short_selections_majorant`, `primaryShellMajorant`, `primaryShellMajorant_power_saving`, `eventually_primary_shell_majorant`, `elementary_certificate_budget_power_saving` | `CertificateMajorant`, `ElementaryAsymptotics` |
| Uniformity in `n₀` (threshold depends on `ε` only) | every `eventually_…` statement quantifies over `n₀` inside the filter | `UniformLocalization`, `CertificateStructure`, `CertificateShapes`, `CertificateCover`, `SelectionCounts`, `CertificateMajorant` |

## Section 7: density and elimination of collisions

| Paper | Lean | Module |
|---|---|---|
| (7.1)–(7.3), induction for `H(N) ≤ N^α` | `eventually_seed_buffer_below_scale`, `eventually_primaryCount_bound`, `eventually_manuscript_primary_bound`, `primaryCount_local_increment` | `PrimaryBootstrap`, `PrimaryLocations` |
| Replacement for Lemma 24; shell cover of `D(N) − D(N/2)` | `newly_deleted_stage_bound`, `finalDeletedShell`, `finalDeletedShell_cover`, `finalDeletedShell_card`, `newConnectorPoints_card`, `shortGapPoints_card` | `DeletedMass` |
| (7.9): `D(N) − D(N/2) = o(N)` | `finalDeletedShell_density_zero`, `connector_mass_density_zero`, `certificateMajorant_interior_mass_saving`, `scaled_mass_density_zero` | `DensityConclusion`, `CertificateMajorant` |
| (7.10) and density one | `finalDeletedShell_counting_difference`, `densityOne_of_finalDeletedShell`, `ratio_zero_of_dyadic_shells`, `densityOne_of_deleted_shells`, `densityOne_of_complement_zero` | `DensityConclusion`, `DyadicDensity` |
| Elimination of collisions in `A` (end of Section 7) | `sweepFinal_no_block_collision`, `eventually_manuscript_no_block_collision`, `typeTwo_is_final_block`, `selected_short_gap_has_certificate`, `gap_intact_final_of_kept` | `FinalCollisions`, `Paper`, `PermanentRegions`, `PrimarySelections`, `Sweep` |

## Points at which the formal proof departs from the text

1. The construction is instantiated with `ε = 1/1000`. Statements are proved for this instance; Theorem 1
   is an existence statement.
2. The paper's simultaneous two-sided closure is implemented as a one-sided insertion (`insertRight`).
   `old_regions_before_new_gap` proves that in a left-to-right sweep no pre-existing region lies to the
   right of a newly selected gap, so the right-hand merge test never applies on reachable states.
3. When several certificates exist at a stage, the paper selects one by a fixed well-ordering. Every
   admissible certificate at stage `t` determines the same gap, namely the one containing `t`
   (`eligible_unique`), so `sweepStep` deletes that gap without choosing a certificate.
4. Lemma 14 in the paper uses the prime number theorem for the lower bound (3.13). The formal proof
   derives a sufficient number of primes in `(x/2, x]` from the hypothesis `JiaShortIntervalBound` at
   exponent `1/16` after the source reduction (`eventually_prime_supply_of_jia`); the prime number
   theorem is not used. This uses the full cited Jia input, not just (5.3) at `θ = 101/1000`.
5. Lemma 11: for actual blocks the bound `|τ| ≤ (h + 2)(log₂ d + 1)` is proved
   (`final_collision_binary_surplus`), which is stronger than (3.5).
6. Lemma 20: the sum of the total degrees of the irreducible factors of `F(X) − G(Y)` over `ℚ` is
   bounded by `2k` rather than `k` (`collision_factor_degree_sum`), and each factor has degree at most
   `2k`. The constant in (5.2) absorbs the difference (`ccdn_per_factor_bound`).
7. Lemma 23, class `C_e`: the sum over `k` splits at degree `12` (`curveDegreeBudget`), giving the powers
   `N^(3θ + 1/2)`, `N^(2θ + 1/3)` and `N^(7θ + 1/12)` (with logarithmic factors) in place of (6.6). At
   `θ = 101/1000` all three exponents lie below `5/6 < 9/10` and below `1 − θ`.
8. The induction (7.3) runs over all integer scales `N` rather than powers of two, with the buffered seed
   `Z ≤ N/2 + 200 ℓ(N)` (`BufferedSeed`, `eventually_primaryCount_bound`).
9. Lemma 24 is replaced by the observation that a deletion below `N` occurs at a stage at most `2N`
   (`newly_deleted_stage_bound`); the shell `(N/2, N]` is then covered by the primary events through
   `2N` (`finalDeletedShell_cover`).
10. Only the qualitative consequence `E(N)/N → 0` of Theorem 21 is used downstream
    (`exceptional_density_zero_of_jia`, `eventually_prime_supply_of_jia`). The count in (5.4) is obtained
    with a power saving from the trivial bound, since `1 − θ < α`
    (`long_gap_count_power_saving`).
