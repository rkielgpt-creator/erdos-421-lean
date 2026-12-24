# Source and statement review

## Statement and scope

The original endpoint theorem is `Erdos421.main_of_cited_analytic_inputs`. This theorem obtains the actual Problem 421 assertion (strictly increasing positive integers, density tending to 1, injectivity over inclusive endpoint pairs) given two hypotheses. Indexing from zero is a harmless convention change from the usual one-based formulation.

The standalone Challenge repeats the original mathematical definitions in a new namespace and copies the proposition content instead of importing the proof project's definitions. The Solution discharges the challenge via the original theorem, and Lean accepted the resulting definitional agreement. The Challenge's single deliberate `sorry` is a statement-only placeholder; no Solution theorem may use it.

## Analytic hypotheses checked against published source

- `JiaShortIntervalBound` matches the prime-existence consequence of Chaohua Jia's theorem on p. 21, *Acta Arithmetica* 76 (1996), DOI 10.4064/aa-76-1-21-84. The published theorem gives, for every sufficiently large positive B and sufficiently small positive epsilon that, for sufficiently large X, all but O(X log^(-B) X) integer n in (X,2X) a positive lower bound 0.005 n^(1/20+epsilon)/log n on the number of primes in the open short interval. Weakening this positive real lower bound to existence yields the deposited input; choosing integer X=N is a specialization. This is a human-readable source alignment check by an AI assistant, not a Lean proof of Jia.
- `CCDNPlaneBound` matches CCDN Theorem 3, DOI 10.2140/ant.2020.14.2261 / arXiv:1904.13109: the affine curve estimate with uniform constant depending only on ambient dimension. Restrict ambient dimension to 2 and integral box radius to integers >= 2. Irreducibility over Q, including non-geometrically irreducible curves, is covered by the reduction using Galois conjugate intersection (Corollary 4.1.4, with plane curve dimension 1). An irreducible polynomial over Q cannot be a unit, so total degree is positive. Rational coefficients are allowed since it defines an integral affine curve over Q; rational denominators can be cleared without changing the zero set. This is not a Lean proof of CCDN.

The two hypotheses remain explicit. No claim of external Palomar registration or human peer review is made. See the dated original verification report and the new build evidence in the provenance directory.

## Related mathematical work and formalizations

The problem was posed by Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 84. The modern problem catalogue is [Erdős Problem 421](https://www.erdosproblems.com/421). Kyle Pratt's [exposition](https://www.erdosproblems.com/static/421-Pratt.pdf) credits Chojecki's proof, earlier ideas of Tao, and Sneiderman's quantitative improvements; it also discusses Sharma's different proof and Selfridge's earlier positive-density construction.

- [Przemek Chojecki, *Distinct Consecutive Products*](https://arxiv.org/abs/2609.17543): the gap-greedy construction and scale-contracting forest controlling rejected gaps. Chojecki publicly announced and linked a preprint on [13 July 2026](https://www.erdosproblems.com/forum/thread/421#post-7497). The arXiv record has a September 2026 identifier and lists 14 July 2026 in its submission history; the July public release is evidenced by the forum post, not the arXiv identifier.
- [R. Sneiderman, *Erdős Problem 421: Audit and reconstruction*](https://github.com/Robby955/erdos-421-audit): improvements to that line of argument.
- [Animish Sharma's modified-greedy development](https://github.com/Animish-Sharma/Erdos/blob/5c55362d54cf1f4af2ef2d1110a4c513cba54afd/421/Erdos421.lean): Lean files first appeared on 2 July, with the linked revision dated 25 July. The source declares nonstandard axioms. Pratt discusses three literature-based inputs. The proof's precise axiom dependencies have not been independently replayed here.
- [Boris Alexeev's Lean proof repository, 26 August 2026](https://github.com/plby/lean-proofs/blob/2f2d9830ca3d77195304577437ba6faa59a00c09/src/latest/ErdosProblems/Erdos421.lean): the gap-greedy proof states the unconditional theorem and reports only the three standard Lean axioms. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/421.lean) links the September 15 revision. These source claims were inspected, not independently rebuilt here.

Kielhorn's July manuscript and September formalization use a separate deletion construction. Its provenance and scope are documented in the original manuscript, supplement and correspondence table. The proofs of other authors and their Lean sources have not been reused in this port. No claim is made that Kielhorn's formalization was the first Lean proof of the problem, that the approaches are unrelated in every mathematical detail, or that exclusive priority has been established.
