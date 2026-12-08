# Congruent triangular tilings of regular polygons

The proposed classification gives two triangular tile shapes for every regular polygon with at least three sides except the triangle, square and regular hexagon. Joining the center to the vertices gives the first shape. Bisecting those isosceles triangles gives the second. Tile vertices may meet the interiors of other tile edges. The number of tiles is unrestricted. [Research note](paper/regular-polygon-tilings.md)

## Uncompiled Lean draft

| Compared declaration | Mathematical content |
|---|---|
| `angleAlternatives` | For the 21 remaining polygon orders, every normalized rational angle triple with the stated integral vertex counts and Galois conditions is standard, is the previously excluded isosceles tip, or belongs to the displayed catalogue. |
| `catalogueSize` | The catalogue contains 17 distinct keys. |
| `noBoundaryCounts` | In all 17 displayed systems, the quadratic coefficient equations exclude nonnegative integer edge counts of positive total length, with the longer-edge requirement at the special decagon corner. |
| `conditionalClassification` | For every allowed order, a triangle shape tiles the regular polygon exactly when it is one of the two standard shapes, conditional on the three geometric inputs below. |

The Euclidean theorem requires three mathematical bridges. `GeometricAngleReduction` derives the rational angle/count and large-order reduction from an actual nonstandard tiling, including the published tip exclusion. `GeometricBoundaryEquations` derives the displayed cyclotomic rows from boundary lengths and tile area, including the decagon corner condition. `SectorConstructions` realizes the two candidate shapes by actual Euclidean triangles. The research note argues these steps. They remain explicit hypotheses in the formal draft. An entry’s presence in the catalogue alone gives no realizability assertion.

The trusted statement file specifies the Euclidean polygon, congruence, disjoint interiors, angle counts, and all 17 coefficient systems. The Solution includes the finite search and the integral row-combination proofs. Checking is split into 21 separate closed Lean decisions, one per polygon order. The statement and solution modules have identical theorem names and types and separate import paths. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Scope and provenance](formalization.yaml)

Lean, Comparator and NanoDa have not been run for this draft. A future mechanical review can use the committed toolchain and dependency manifest with `lake build` and the registry’s Comparator workflow. The runtime of the large per-order kernel checks remains unmeasured.

## Independent arithmetic replay

The optional Python computations are independent checks on the finite part. Lake reads the checked-in Lean coefficient data directly. From the repository root, with Python 3.10 or later, run

```sh
python -m pip install -r scripts/requirements.txt
python scripts/regular_polygon_checker.py
python scripts/verify_angle_search.py
python scripts/export_certificates.py --check
```

The corner and Galois conditions leave 24 extra candidates and six integer separation directions exclude seven. Positive row combinations exclude 13 of the remaining cases. Three pentagon cases and one decagon case use separate arithmetic or geometric contradictions.
