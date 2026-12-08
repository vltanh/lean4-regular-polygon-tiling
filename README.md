# Congruent triangular tilings of regular polygons

The proposed classification gives two triangular tile shapes for every regular polygon with at least three sides except the triangle, square and regular hexagon. Joining the center to the vertices gives the first shape. Bisecting those isosceles triangles gives the second. Tile vertices may meet the interiors of other tile edges. The number of tiles is unrestricted. [Research note](paper/regular-polygon-tilings.md)

## Uncompiled Lean draft

| Compared declaration | Mathematical content |
|---|---|
| `angleAlternatives` | For the 21 remaining polygon orders, every normalized rational angle triple with the stated integral vertex counts and Galois conditions is standard, is the previously excluded isosceles tip, or belongs to the displayed catalogue. |
| `catalogueSize` | The catalogue contains 17 distinct keys. |
| `noBoundaryCounts` | In all 17 displayed systems, the quadratic coefficient equations exclude nonnegative integer edge counts of positive total length, with the longer-edge requirement at the special decagon corner. |
| `noTrigonometricCounts` | The actual sine and polygon-area equation has no integer tile count for any of the 17 triples and admissible boundary counts. |
| `sectorShapesDistinct` | At every allowed order the full sector and half sector have distinct angle triples, even after relabelling. |
| `sectorTileCounts` | Every regular n-gon with n ≥ 3 has a centre fan of exactly n congruent triangles and a midpoint subdivision of exactly 2n congruent triangles. |
| `canonicalRealizes` | Both standard angle triples and all their relabellings are realizable for every n ≥ 3. |
| `polygon_area` | Lebesgue area of the convex hull of the unit-circle vertices is n sin(2π/n)/2. |
| `conditionalClassification` | The unrestricted equivalence uses the two remaining hypotheses about actual tilings. |

For the centre fan, choose an edge whose outward unit normal has largest scalar product with the point in question. Comparing this normal with the two adjacent normals gives nonnegative barycentric coordinates. The supporting chord bounds their sum by one. Distinct sectors maximize different linear forms and their interiors are disjoint. Bisecting each chord at its midpoint gives the second tiling. The cosine law identifies the angles of both prototypes. These constructions include the triangle, square and hexagon. [Fan proof](RegularPolygonTiling/SectorFan.lean) · [Angles](RegularPolygonTiling/SectorAngles.lean)

Finite additivity of Lebesgue area and the determinant formula for a triangle give the total area of every actual tiling. The sine rule fixes the length scale from its prototype. Two formal obligations remain for uniqueness. `GeometricAngleReduction` passes from a nonstandard tiling to the published rational-angle restrictions and the finite vertex-count conditions. `GeometricBoundaryCounts` supplies a polygon edge partitioned into whole tile sides, including a side of one of the two longer types at the exceptional decagon. [Area proof](RegularPolygonTiling/PolygonArea.lean) · [Remaining boundary statement](RegularPolygonTiling/Interface.lean)

The trusted statement file specifies the Euclidean polygon, congruence, disjoint interiors, angle counts, and all 17 coefficient systems. The Solution includes the finite search and the integral row-combination proofs. Checking is split into 21 separate closed Lean decisions, one per polygon order. The area argument eliminates the side scale, evaluates the resulting sine equation at a primitive root, and takes weighted sums over its powers to derive all 65 integer rows. The statement and solution modules declare the same theorem names and types along separate import paths. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Scope and provenance](formalization.yaml)

Lean, Comparator and NanoDa have not been run for this draft. A future mechanical review can use the committed toolchain and dependency manifest with `lake build` and the registry’s Comparator workflow. The runtime of the large per-order kernel checks remains unmeasured.

## Independent arithmetic replay

The optional Python computations are independent checks on the finite part. Lake reads the checked-in Lean coefficient data directly. From the repository root, with Python 3.10 or later, run

```sh
python -m pip install -r scripts/requirements.txt
python scripts/regular_polygon_checker.py
python scripts/verify_angle_search.py
python scripts/export_certificates.py --check
python scripts/verify_area_weights.py
```

The corner and Galois conditions leave 24 extra candidates and six integer separation directions exclude seven. Positive row combinations exclude 13 of the remaining cases. Three pentagon cases and one decagon case use separate contradictions. The fourth replay reads the Lean tables and checks all 17 masks and all 65 coefficient identities with integer arithmetic.
