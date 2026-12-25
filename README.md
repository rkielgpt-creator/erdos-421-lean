# Erdős Problem 421: Ryan Kielhorn’s July 2026 proof and September Lean formalization

**Archival provenance, not a new December proof:** the [July 10, 2026 manuscript](https://doi.org/10.5281/zenodo.21287065) and [September 12, 2026 Lean deposit](https://doi.org/10.5281/zenodo.22730203) precede this repository. The July manuscript preceded Chojecki’s [13 July public announcement and linked preprint of the credited gap-greedy proof](https://www.erdosproblems.com/forum/thread/421#post-7497); the September Lean certification followed that announcement and Pratt’s exposition. Other Lean developments predate the September certification, as documented in [REVIEW.md](REVIEW.md#related-mathematical-work-and-formalizations). The archival import commit preserves the deposited source. The December 2026 changes port the existing proof to a currently supported Lean version; see [PROVENANCE.md](PROVENANCE.md) and [REVIEW.md](REVIEW.md).

**Verification and citation:** The December compatibility port is registered in [Palomar, PALOMAR-2026-12-25-000031 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000031&version=1). The registry records successful Lean, con-ron and nanoda checks of the conditional theorem at the registered source snapshot. Please cite the July 10 manuscript for the original argument and the September 12 deposit for the historical Lean formalization; the Palomar entry documents the subsequent compatibility port.

This directory contains a Lean 4 / Mathlib formalization of the proof of Theorem 1 of the paper
*Distinct consecutive products in a density-one set via prime-gap deletions* (Erdős Problem 421).
The development formalizes the deletion construction and proves the structural and counting results
needed for Theorem 1, including the final elimination of collisions. The proofs are checked by the
Lean kernel. It fixes one admissible parameter value and uses the sufficient replacement estimates
and arguments documented in the supplement; it does not formalize every displayed intermediate
estimate in the paper verbatim. The two results that the paper cites from the literature, the affine-curve estimate
of Castryck, Cluckers, Dittmann and Nguyen (Theorem 19) and Jia's theorem on primes in almost all short
intervals (Theorem 21), are not formalized. They enter the final theorem as explicit hypotheses.

The accompanying [September supplement](provenance/Erdos421_lean_supplement.pdf) states the formal theorem and its hypotheses,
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

The historical deposit pins Lean 4.19.0 and Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its original sources, log and
documentation are available from the September Zenodo DOI and the
archive-import Git commit. Its report is preserved at
[provenance/VERIFICATION.txt](provenance/VERIFICATION.txt).

The modern port pins Lean 4.37.1 and Mathlib commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` in the Lake manifest.

```bash
lake exe cache get      # pinned Mathlib dependency cache
python3 verify.py       # build, batch axiom audit, and solution audit
# An isolated statement/proof comparison; a clean checkout and bubblewrap are required:
lake comparator --config comparator.json
```

The original audit checks 927 named public theorems; only `propext`,
`Classical.choice` and `Quot.sound` are allowed. These are standard Lean axioms.
The standalone Challenge deliberately leaves the compared statement without
proof; the Solution must contain neither a proof hole nor an extra axiom.
The pinned historical build completed 2,751 jobs; the modern build completed
6,697 jobs. Both completed all 927 original theorem-level axiom checks
in 141 module batches. The Solution endpoint and historical endpoints use
only standard Lean axioms. See the [fresh build evidence](provenance/rebuild-2026-12-24/).

The registered [Palomar v1 record](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000031&version=1) checks the conditional Lean implication from the two explicitly stated literature inputs. It does not formalize those inputs, constitute human peer review, or determine priority or novelty. The original dated manuscript and formalization deposits remain the archival references.
