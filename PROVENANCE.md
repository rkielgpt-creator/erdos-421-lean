# Provenance and dates

**2 July 2026:** Animish Sharma's [Lean development](https://github.com/Animish-Sharma/Erdos/commit/700177dcecfe41b2c68fe05e85f865182d9980d2) appeared on GitHub. Its later July 25 revision declares nonstandard axioms.

**10 July 2026:** Ryan Kielhorn published his [original manuscript](https://doi.org/10.5281/zenodo.21287065) on Zenodo (DOI 10.5281/zenodo.21287065).

**13 July 2026:** Chojecki [announced the gap-greedy proof and linked its preprint](https://www.erdosproblems.com/forum/thread/421#post-7497) on the public problem forum. A subsequent [moderator post](https://www.erdosproblems.com/forum/thread/421#post-7500) linked Kielhorn's July manuscript. The problem catalogue acknowledged the later exposition on 1 September. Chojecki's [arXiv record](https://arxiv.org/abs/2609.17543) has a September 2026 identifier and lists 14 July 2026 in its submission history; the dated forum post independently establishes the public July release.

**26 August 2026:** The [gap-greedy Lean proof](https://github.com/plby/lean-proofs/commit/2f2d9830ca3d77195304577437ba6faa59a00c09) appeared in Boris Alexeev's repository. The endpoint source reports only standard Lean axioms. Formal Conjectures links a September 15 revision. These are distinct from Kielhorn's deposited formalization.

**12 September 2026:** Ryan Kielhorn deposited the [existing Lean formalization](https://doi.org/10.5281/zenodo.22730203) on Zenodo (DOI 10.5281/zenodo.22730203). The deposit includes the complete Lean 4.19.0 / Mathlib project, supplement, source correspondence, historical verification report, and file hashes. This formalization deposit postdates both the July public release of the gap-greedy preprint and the September acknowledgement. It is the Lean certification date, not the date of the July manuscript. The statement derives the density-one construction from two explicitly stated analytic results in the literature, not custom axioms.

**24 December 2026:** This Git repository was initiated by reproducing that deposited project. The first import commit preserves the Lean source as downloaded. Subsequent commits port the existing development to Lean 4.37.1, alter dependency/import interfaces, and provide a Palomar-compatible statement and proved solution. No Git commit date is backdated. The date of a future external verification or registry entry is its verification date, not the date of the manuscript or original Lean deposit.

Both records' PDF copies have SHA-256 `73864de6837128a295fd4ba868e6adf679e861d4e0d38a9f311e2f2e30fcae8a`. The September Lean ZIP SHA-256 is `cf2aa6e3fe2e422b576bf204f016236cac2b8b4cd8929ccca69ec35341e133f8` (Zenodo MD5 `0197b066ee482811c4e663938ea55859`). All 158 entries of the deposited SHA256SUMS validated. The two analytical manuscript LaTeX files from the July and September records also match byte-for-byte (SHA-256 `b0c795fef802b87bbb3f3456f69c1de73774705c07520425c8f62c4fbeb1a7bb`). The original records each specify CC BY 4.0.

These timestamps establish the existence and public availability of the artifacts by the recorded dates. They do not by themselves adjudicate exclusive priority, the correctness of every intermediate manuscript estimate, or whether distinct efforts influenced each other.

The accepted exposition follows different work. The present repository does not reproduce that later proof.
