Distinct consecutive products in a density-one set via prime-gap deletions
Ryan Kielhorn

Submission set reviewed 10 September 2026
---------------------------------------
Erdos421_submission_named.pdf   Original analytical paper (July 2026).
Erdos421_lean_supplement.pdf    Revised supplement: formal theorem, explicit literature
                               inputs, correspondence and proof variations, verification.
Erdos421_lean_supplement.tex    Editable source of the revised supplement.
Erdos421-lean/                 Lean 4 / Mathlib sources, audit, drivers, original log,
                               reproduction instructions and correspondence table.
VERIFICATION.txt              Completed independent verification and full audit evidence.
CHANGES.md                     Review findings, changes and validation of this revision.
SHA256SUMS                    Hashes of all packaged files except this checksum file.

The main theorem is verified conditional on the affine-curve bound of Castryck,
Cluckers, Dittmann and Nguyen and the short-interval prime result of Jia. Both are
stated explicitly in the supplement. They are the only unformalized literature
inputs to the main theorem. The formal proof uses the documented variants of
some intermediate estimates; it is not a verbatim formalization of every equation.

Independent verification is complete: 143 source modules passed and all 927
public theorem axiom checks passed. The current proof sources and Audit.lean
are identical to the checked originals. The original supplied verification.log
is retained unchanged as historical evidence; its obsolete final status wording
has been corrected in both verification drivers. See VERIFICATION.txt and CHANGES.md.

Check the delivered files from this directory before rebuilding:
  sha256sum -c SHA256SUMS

Reproduce Lean verification from Erdos421-lean/ with the pinned toolchain installed:
  lake exe cache get
  lake build
  lake env lean Audit.lean
Alternative: python3 verify.py (or lake run verify); see Erdos421-lean/README.md.
Pinned Lean: leanprover/lean4:v4.19.0.
Pinned Mathlib: c44e0c8ee63ca166450922a373c7409c5d26b00b.

Rebuild the supplement from this directory with XeLaTeX (two runs):
  xelatex -halt-on-error Erdos421_lean_supplement.tex
  xelatex -halt-on-error Erdos421_lean_supplement.tex
It uses Latin Modern Roman, Latin Modern Math and DejaVu Sans Mono.
The original manuscript's LaTeX source was not supplied and is not included.
