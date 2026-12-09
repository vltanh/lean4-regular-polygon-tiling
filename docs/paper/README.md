# Manuscript

[Read the paper](main.pdf), *Congruent triangular tilings of regular polygons*.

The paper states the classification, gives the fan constructions, and describes
the incidence, cyclotomic, and area arguments. It also gives congruent triangle
tilings of the square and regular hexagon. The verification section identifies
the corresponding statements and proofs in Lean.

## Build

From this directory, run `make` with `latexmk` and `pdflatex` installed, or
`make TECTONIC=tectonic` with Tectonic. Run `make check` with the same choice
of compiler to rebuild `main.pdf` and check references and overflowing lines.

[main.tex](main.tex) orders the [sections](sections/) and
[appendix](appendices/). The bibliography is in [references.tex](references.tex).
