# December 24, 2026 verification

- Historical Lean 4.19.0 project: 2,751 build jobs succeeded. A fresh audit of all 927 named public theorems in 141 module batches passed.
- Modern Lean 4.37.1 project: 6,697 build jobs succeeded. All 927 historical public theorems passed the same fresh 141-batch audit, along with three new compatibility lemmas. All permitted axioms are standard Lean axioms. Both historical endpoints and the independently declared modern Solution endpoint passed.
- Comparator, using exports of the locally built Challenge and Solution: statement comparison and axiom checks both returned success. The sandboxed external-kernel stage could not run in this environment (bubblewrap network namespace setup denied). The clean checkout Comparator also failed during sandbox setup. These are environment failures, not a full Comparator pass.
- Separately, the bundled Lean checker accepted the locally generated Solution export (exit status 0; the checker is silent on success). This is a direct local kernel replay, not a sandboxed Comparator or Palomar pipeline verdict.
- The two literature hypotheses remain explicit, unformalized theorem hypotheses. The Challenge has an intentional statement hole; the Solution contains no proof hole or unapproved axiom. Neither this replay nor the historical report is independent human peer review.

The SHA-256 digests of the exports used for the Comparator and checker were:

- Challenge: `e818f9571241762398c8a115d3457a106fad150fc137b05a9747406274a6b6b5`
- Solution: `e4d957c392a050879a3201a457d34f5f4c3e6945c08e560c71a8e1cf955a5222`
