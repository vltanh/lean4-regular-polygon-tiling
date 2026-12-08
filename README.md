# Congruent triangular tilings of regular polygons

The proof candidate establishes Laczkovich's 2012 conjecture. For every regular polygon except the equilateral triangle, square and regular hexagon, exactly two triangle shapes can tile it by finitely many congruent copies. Joining the center to the vertices gives the first shape. Bisecting each central triangle gives the second. The number of tiles is unrestricted, and a tile vertex may meet the interior of another tile edge.

The proof combines Laczkovich's published theorems with a finite search over 21 polygon orders. The angle and conjugacy tests leave 17 extra candidate shapes. Exact boundary and area equations exclude 13 of them by positivity. Three pentagon candidates and one decagon candidate have short final contradictions. [Proof and references](paper/regular-polygon-tilings.md)

## Reproduce the computation

From the repository root, run these commands with Python 3.10 or later.

```sh
python -m pip install -r scripts/requirements.txt
python scripts/regular_polygon_checker.py
python scripts/verify_angle_search.py
python scripts/export_certificates.py --check
```

The first checker uses rational Gaussian elimination and real-cyclotomic polynomials. It should report 17 extra shapes, with four needing the hand arguments in the proof. The second command replays the Lean angle filter. The corner and Galois tests leave 24 candidates, then six directions for comparing counts exclude seven. It compares the complete set of 17 surviving angle triples with the committed records. The export check independently constructs integral row-combination certificates, including a strictly positive row in each of the 13 positivity cases, and compares the complete result with the committed Lean data. Running the exporter without an argument regenerates that file.

## Uncompiled Lean draft

`RegularPolygonTiling.classification` states the equivalence for a polygon defined by its actual Euclidean vertices and finite tilings by congruent triangles with disjoint interiors. The draft includes the distinctness of the standard triangle shapes, the angle bounds, the certificate identities for the 17 survivors and proofs of their algebraic obstructions. The angle search enumerates rational candidates for all 21 orders and tests integer angle sums, conjugacy constraints and six exact inequalities from vertex counts. `raw_complete` derives the search bounds and label choices from `AngleConditions`. `localTests_complete` proves the inequalities preserve every candidate with valid global angle counts. `finite_output` uses `native_decide` to assert that evaluating the whole search produces exactly the 17 certificate keys. This step relies on Lean's native evaluation. The row-combination identities use ordinary `decide`. The source has not been compiled or kernel-checked here.

The Lean statement takes three explicit hypotheses. These are the remaining formalization obligations.

| Hypothesis | Mathematical content |
|---|---|
| `GeometricAngleReduction` | Apply the cited geometric results and count angles at tile vertices to obtain a rational candidate of one of the 21 orders. |
| `BoundaryAreaReduction` | Convert a geometric tiling into integer counts of boundary edges, deduce the cyclotomic coefficient equations and justify the longer boundary edge at a decagon corner. |
| `SectorConstructions` | Construct the center sectors and their halves as tilings in the Euclidean model. |

The paper presents the arguments for these hypotheses. The Python checks do not establish the correspondence between the entire geometric argument and its Lean encoding. For a later compilation with the pinned Lean and mathlib versions, run `lake update`, `lake exe cache get` and `lake build`.
