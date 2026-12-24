# Submission review and revision — 10 September 2026

The review found no mismatch in the main theorem's conclusion or in the two cited analytic inputs,
and no mathematical correction was identified in the parts reviewed. The changes below clarify
what is formally proved and make the verification evidence and submission files easier to check.
They do not extend Lean verification to every displayed intermediate estimate in the paper.

## Mathematical correspondence

- `MainStatement` asserts a strictly increasing sequence of positive integers with density-one
  range and injective consecutive products on all endpoint pairs `u ≤ v`. Indexing from zero rather
  than one does not change Theorem 1. Integer-cutoff density implies the paper's real-cutoff version
  by taking `N = floor(X)`.
- `CCDNPlaneBound` is the plane case of the published affine-curve theorem at integer radii. Its
  irreducibility condition is over the rationals; geometric irreducibility is not required. The
  constant is uniform in the curve and degree. See [Castryck–Cluckers–Dittmann–Nguyen, Theorem 3,
  published p. 2264](https://msp.org/ant/2020/14-8/ant-v14-n8-p09-p.pdf).
- `JiaShortIntervalBound` uses the discrete open intervals and the order of quantifiers supplied
  by [Jia's published theorem, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf).
  The formal proof derives an exceptional-set bound at exponent `1/16` and uses it for prime
  supply as well as long-gap control. This is why the relevant external assumption is the full
  cited Jia statement, not only equation (5.3) at the manuscript's fixed exponent `101/1000`.
- The main theorem has exactly these two explicit analytic hypotheses. Collision elimination is
  proved without them; the density argument uses them. The fixed parameter, closure implementation,
  prime-supply argument, degree bounds, certificate estimates and shell bookkeeping have the
  documented variants. Their sufficient role in proving Theorem 1 is distinct from reproducing each
  displayed estimate verbatim.

This is a review of the formal statement, its external inputs, and the documented correspondence,
not an additional kernel certification of the prose manuscript or a line-by-line formalization of
every equation in it.

## Changes made

1. **Supplement and project README:** replaced overly broad claims about exact correspondence
   with the scope actually established. Clarified that the list of 59 modules is an import closure.
2. **Correspondence tables:** explicitly marked replacement arguments for prime supply, the
   ordinary-curve estimate and Lemma 24. Clarified the `1/16` Jia input and the sufficient pinned-curve
   estimates. Added the integer-to-real density explanation.
3. **Verification drivers:** replaced the misleading success text "the main theorem is still
   unproved" with a statement that the main theorem is verified conditional on the two named
   inputs. In `verify.py`, `CHECKED` is now printed only after confirming subprocess success.
   The checking procedure, trust setting and failure propagation are unchanged.
4. **Verification provenance:** included the completed independent report as `VERIFICATION.txt`,
   with all 143 source checks and all 927 axiom checks. The original supplied `verification.log`
   remains byte-identical and is clearly identified as historical; its wording was not edited to
   simulate a new run.
5. **File integrity and sources:** added top-level checksums for the whole submission and refreshed
   the project checksums. Removed the hash entry for a manuscript LaTeX file that was not supplied.
   Identified the actual accompanying manuscript in the supplement bibliography, and added the two
   published papers' DOI links.
6. **Reproduction:** updated the root inventory and instructions for checking hashes, running Lean,
   and rebuilding the supplement from its included source.

The analytical manuscript PDF, all 142 source modules, the root `Erdos421.lean`, `Audit.lean`,
the pinned toolchain and dependency manifest are unchanged from the original upload. No proof
repair was needed. The independent report describes the original submission, before the present
documentation and status-reporting edits; the unchanged proof files preserve its relevance.

## Validation of this revision

- Compared against the original ZIP: all 144 Lean source/root/audit files are byte-identical,
  excluding the deliberately revised `lakefile.lean`. The manuscript PDF, dependency pins and
  historical log also match their originals exactly.
- Parsed the revised Python driver successfully. Lake successfully compiled and loaded the
  revised configuration and listed both verification scripts.
- Rebuilt the supplement with XeLaTeX and checked all 13 rendered pages. The final build has no
  unresolved references, missing-character warnings or overfull boxes. The main statement's
  definition block is kept together on one page.
- Matched the 927 distinct theorem entries in the included independent audit evidence against
  the original `Audit.lean` list, with no omissions or substitutions.
- Verified both checksum manifests against the files in the delivered ZIP, and checked ZIP
  integrity. The ZIP contains the submission files, with no local toolchain or build cache.

The complete Lean source verification and axiom audit were already finished before this revision.
They were not rerun for these documentation and status-reporting changes.

## Publication metadata

The manuscript's LaTeX source was not in the supplied ZIP. It is not required to verify the Lean
development, but including it would help readers reproduce the manuscript PDF. Once the Zenodo
version DOI is available, it can also be added to the supplement's reference to the accompanying
paper. No unavailable source file or unverified Zenodo DOI has been invented.
