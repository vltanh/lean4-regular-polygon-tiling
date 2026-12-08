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
| `exceptional_impossible_except_decagon` | Sixteen listed normalized triples are impossible in actual Euclidean tilings, allowing any finite number of pieces and T-junctions. |
| `classification_up_to_decagon` | Under the geometric angle reduction alone, every noncanonical possibility has n = 10 and normalized angles (1, 2, 7)/10. |
| `conditionalClassification` | The unrestricted equivalence follows after also supplying the longer-side incidence at a decagon corner. |

For the centre fan, choose an edge whose outward unit normal has largest scalar product with the point in question. Comparing this normal with the two adjacent normals gives nonnegative barycentric coordinates. The supporting chord bounds their sum by one. Distinct sectors maximize different linear forms and their interiors are disjoint. Bisecting each chord at its midpoint gives the second tiling. The cosine law identifies the angles of both prototypes. These constructions include the triangle, square and hexagon. [Fan proof](RegularPolygonTiling/SectorFan.lean) · [Angles](RegularPolygonTiling/SectorAngles.lean)

The determinant formula and finite additivity give the exact total area of an actual tiling. On a supporting polygon side, each tile contributes either a full edge, a single point, or nothing. Two tiles have at most one common point there: positive-length overlap would force a separating line for their interiors to be the common supporting line. Pulling the dissection back to the unit interval and adding lengths gives nonnegative integer counts of whole prototype sides. With the sine rule, this supplies the hypotheses of the obstruction for sixteen of the seventeen triples. [Area identity](RegularPolygonTiling/PolygonArea.lean) · [Boundary partition](RegularPolygonTiling/SupportingEdges.lean) · [First polygon edge](RegularPolygonTiling/FirstPolygonSide.lean)

Two tasks remain for the full classification. `GeometricAngleReduction` passes from a nonstandard tiling to the published rational-angle and counting restrictions. `DecagonMarkedSide` requires a tile in the (1, 2, 7)/10 decagon case to touch a polygon edge along a segment longer than the prototype’s shortest side. The marked tile is retained when its edge is added to the boundary sum. The local integer corner calculation already forces the angles 18° and 126° when at most two tile angles meet there. The geometric passage from that corner to a marked tile edge remains a hypothesis. [Classification statements](Challenge.lean)

The main statement file specifies the Euclidean polygon, congruence, disjoint interiors, angle counts and the 17 angle triples. A separate statement file displays the integer coefficient matrices. [Boundary matrices](BoundaryChallenge.lean) · [Boundary comparator](boundary-comparator.json) The Solution includes the finite search and the integral row-combination proofs. Checking is split into 21 separate closed Lean decisions, one per polygon order. The area argument eliminates the side scale, evaluates the resulting sine equation at a primitive root, and takes weighted sums over its powers to derive all 65 integer rows. The statement and solution modules declare the same theorem names and types along separate import paths. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Scope and provenance](formalization.yaml)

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
