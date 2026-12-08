# Congruent triangular tilings of regular polygons

The proof candidate establishes Laczkovich's 2012 conjecture. For every regular polygon except the equilateral triangle, square and regular hexagon, exactly two triangle shapes can tile it by finitely many congruent copies. Joining the center to the vertices gives the first shape. Bisecting each central triangle gives the second. The number of tiles is unrestricted, and a tile vertex may meet the interior of another tile edge.

The proof combines Laczkovich's published theorems with a finite search over 21 polygon orders. The angle and conjugacy tests leave 17 extra candidate shapes. Exact boundary and area equations exclude 13 of them by positivity. Three pentagon candidates and one decagon candidate have short final contradictions. [Proof and references](paper/regular-polygon-tilings.md)

## Reproduce the computation

From the repository root, run these commands with Python 3.10 or later.

```sh
python -m pip install -r scripts/requirements.txt
python scripts/regular_polygon_checker.py
python scripts/export_certificates.py --check
```

The first checker uses rational Gaussian elimination and real-cyclotomic polynomials. It should report 17 extra shapes, with four needing the hand arguments in the proof. The export check independently constructs integral row-combination certificates, including a strictly positive row in each of the 13 positivity cases, and compares the complete result with the committed Lean data. Running the exporter without an argument regenerates that file.

## Uncompiled Lean draft

`RegularPolygonTiling.classification` states the equivalence for a polygon defined by its actual Euclidean vertices and finite tilings by congruent triangles with disjoint interiors. The draft includes the distinctness of the standard triangle shapes, the angle bounds, the certificate identities for the 17 survivors and proofs of their algebraic obstructions. The data use six coefficients for the boundary monomials and ordinary Lean `decide` for integer identities. The source has not been compiled or kernel-checked here.

The Lean statement takes four explicit hypotheses. These are the remaining formalization obligations.

| Hypothesis | Mathematical content |
|---|---|
| `GeometricAngleReduction` | Apply the cited geometric results and count angles at tile vertices to obtain a rational candidate of one of the 21 orders. |
| `EnumerationComplete` | Show that the Lean angle-count predicate implies membership in the 17-case table. The Python checker carries out the finite enumeration. |
| `BoundaryAreaReduction` | Convert a geometric tiling into integer counts of boundary edges, deduce the cyclotomic coefficient equations and justify the longer boundary edge at a decagon corner. |
| `SectorConstructions` | Construct the center sectors and their halves as tilings in the Euclidean model. |

The paper presents the arguments for these hypotheses. The two Python checks do not establish the correspondence between the entire geometric argument and its Lean encoding. For a later compilation with the pinned Lean and mathlib versions, run `lake update`, `lake exe cache get` and `lake build`.
