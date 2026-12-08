# Congruent triangular tilings of regular polygons

The proposed classification gives two triangular tile shapes for every regular polygon with at least three sides except the triangle, square and regular hexagon. Joining the center to the vertices gives the first shape. Bisecting those isosceles triangles gives the second. Tile vertices may meet the interiors of other tile edges. The number of tiles is unrestricted. [Research note](paper/regular-polygon-tilings.md)

## Result and scope

The main Lean declaration is `regular_polygon_classification`. For each admissible number of sides it states that a finite dissection into congruent triangles exists exactly for the two angle triples above. The theorem takes the polygon order, an angle list and the admissibility conditions. The source includes its own proof of the large-order case and of the regular-tiling case. Lean, Comparator and NanoDa verification are pending. [Theorem](Solution.lean) · [Independent challenge](Challenge.lean) · [Research note](paper/regular-polygon-tilings.md)

Laczkovich’s 2012 Theorem 3.4 classified regular congruent tilings and settled all orders above 420. Combining its tip exclusion (Lemma 3.5) with his 2021 Theorem 1.1 gives the two-shape result for every order at least 25 except 30 and 42. These results leave 21 admissible orders: 5, every order from 7 through 24, 30 and 42. The proposed extension covers those 21. The independent finite replay through 420 also checks orders already covered in the literature. [2012 paper](https://doi.org/10.1007/s00454-012-9404-x) · [2021 paper](https://doi.org/10.1007/s00454-021-00297-1)

| Finite search through 420 | Count |
|---|---:|
| Admissible polygon orders | 415 |
| Normalized integer keys generated | 7,674,019 |
| Keys passing the conjugated-area sign test | 1,276 |
| Keys remaining after vertex balance | 1,271 |
| Canonical candidates, two per order | 830 |
| Excluded isosceles tips, one per order | 415 |
| Further shapes eliminated by exact certificates | 26 |

The 26 exceptions comprise the original 17, seven additional keys from allowing unrestricted corner counts, and two keys at order 60. Each of the nine new cases has an integer certificate with positive quadratic coefficients. The finite search test includes every candidate generated from an actual irregular dissection. [Candidate completeness](RegularPolygonTiling/CapFreeIncidence.lean) · [Order tests](RegularPolygonTiling/BoundedOrders.lean) · [Additional certificates](RegularPolygonTiling/ExtraAreaObstructions.lean)

## Uncompiled Lean draft

| Compared declaration | Mathematical content |
|---|---|
| `regular_polygon_classification` | The full equivalence for all admissible orders. |
| `classification_from_one_large_galois_corner` | Derives the equivalence from the conjugate angle equations at one original corner in each large irregular dissection. |
| `classification_to_420` | Every allowed polygon order through 420 admits exactly the two standard tile shapes, with arbitrary tile counts and T-junctions. |
| `classification_from_2012_tail` | The full equivalence follows from the published 2012 uniqueness result for orders above 420. That result is an explicit Lean hypothesis. |
| `geometric_extremal_routing` | Straight marked-side runs in the finite dissection form a directed graph. Triangle fans at the boundary and passing edges supply all the local matching conditions. |
| `regular_metric_law` and `regular_center_shape` | Paired vertex counts force the metric alternative. At every allowed order a regular tiling has the centre-fan shape, with angles (π/2−π/n, π/2−π/n, 2π/n). |
| `angleAlternatives` | For the 21 remaining polygon orders, every normalized rational angle triple with the stated integral vertex counts and Galois conditions is standard, is the previously excluded isosceles tip, or belongs to the displayed catalogue. |
| `finite_irregular_classification` | At every order in the 21-order list, a sorted irregular Euclidean dissection has canonical angles, for any number of congruent tiles and arbitrary T-junctions. |
| `catalogueSize` | The catalogue contains 17 distinct keys. |
| `noBoundaryCounts` | In all 17 displayed systems, the quadratic coefficient equations exclude nonnegative integer edge counts of positive total length, with the longer-edge requirement at the special decagon corner. |
| `noTrigonometricCounts` | The actual sine and polygon-area equation has no integer tile count for any of the 17 triples and admissible boundary counts. |
| `sectorShapesDistinct` | At every allowed order the full sector and half sector have distinct angle triples, even after relabelling. |
| `sectorTileCounts` | Every regular n-gon with n ≥ 3 has a centre fan of exactly n congruent triangles and a midpoint subdivision of exactly 2n congruent triangles. |
| `canonicalRealizes` | Both standard angle triples and all their relabellings are realizable for every n ≥ 3. |
| `polygon_area` | Lebesgue area of the convex hull of the unit-circle vertices is n sin(2π/n)/2. |
| `exceptional_impossible_except_decagon` | Sixteen listed normalized triples are impossible in actual Euclidean tilings, allowing any finite number of pieces and T-junctions. |
| `tipShapeImpossible` | For every allowed order, the isosceles triangle with two angles π/n cannot tile the polygon. |
| `classification_up_to_decagon` | Under the geometric angle reduction alone, every noncanonical possibility has n = 10 and normalized angles (1, 2, 7)/10. |
| `exceptional_impossible` | All seventeen catalogue shapes are excluded from arbitrary congruent dissections. |
| `unpaired_vertex_angle` | If two labels have the same multiplicity at every vertex, the third angle equals the polygon corner or its supplement. |
| `paired_sides_equal_of_ratio` | When two labels have equal multiplicities everywhere and their opposite side lengths have a rational ratio, those lengths are equal. |
| `regular_metric_of_extremal_routing` | A marked-side graph for an extremal paired side contradicts the bound of two exceptional vertices. |
| `classification_of_routing_and_large_order` | Classification follows from this local graph construction and the rational large-order theorem. |
| `regular_sides_incommensurable` | A regular tiling at an allowed order must have two incommensurable tile sides. |
| `regular_classification_of_metric` | The regular-tiling classification follows from the published side-length alternative. |
| `classification_of_metric_and_corner_cap` | The unrestricted classification follows from the regular metric alternative, the large-order theorem and the two-angle cap at corners of the finite orders. |
| `classification_of_corner_cap` | The final equivalence needs the regular-tiling and large-order theorems and the finite corner cap. Conjugacy in this search follows from the area equation. |
| `conditionalClassification` | The unrestricted equivalence follows from the global geometric angle reduction. |
| `labelled_vertex_weights` | The actual corner counts have weight 1−2/n. At every other tile vertex the weight is 1 or 2, including T-junctions. |
| `classification_of_published_angle_laws` | Gives the unrestricted classification from the three explicit hypotheses about irregular tilings, large orders, and the original polygon corners. |
| `irregular_incidence_rank` | Every irregular tiling has two vertex-count rows which, together with the triangle angle sum, form an invertible system. |
| `irregular_angles_rational` | Every irregular congruent tiling at an allowed order has three rational multiples of π as its tile angles. |
| `classification_of_geometric_laws` | Gives the full classification assuming the regular-tiling theorem, the large-order theorem, and the original-corner conditions. |

For the centre fan, choose an edge whose outward unit normal has largest scalar product with the point in question. Comparing this normal with the two adjacent normals gives nonnegative barycentric coordinates. The supporting chord bounds their sum by one. Distinct sectors maximize different linear forms and their interiors are disjoint. Bisecting each chord at its midpoint gives the second tiling. The cosine law identifies the angles of both prototypes. These constructions include the triangle, square and hexagon. [Fan proof](RegularPolygonTiling/SectorFan.lean) · [Angles](RegularPolygonTiling/SectorAngles.lean)

The determinant formula and finite additivity give the exact total area of an actual tiling. On a supporting polygon side, each tile contributes either a full edge, a single point, or nothing. Two tiles have at most one common point there: positive-length overlap would force a separating line for their interiors to be the common supporting line. Pulling the dissection back to the unit interval and adding lengths gives nonnegative integer counts of whole prototype sides. With the sine rule, this supplies the hypotheses of the obstruction for sixteen of the seventeen triples. [Area identity](RegularPolygonTiling/PolygonArea.lean) · [Boundary partition](RegularPolygonTiling/SupportingEdges.lean) · [First polygon edge](RegularPolygonTiling/FirstPolygonSide.lean)

For the exceptional decagon, the coefficient equations force every boundary tile edge to be the shortest side. Such an edge has one 126° endpoint and one 36° endpoint. Following their order along a polygon side forces either two 126° endpoints at a straight boundary point, or a 126° endpoint at an original 144° corner alongside an angle of at least 36°. Both alternatives contradict disjoint interiors. The separate isosceles tip family is excluded at every allowed order by evaluating its boundary-area equation at two primitive roots of unity. [Decagon proof](RegularPolygonTiling/DecagonIncidence.lean) · [Isosceles tip proof](RegularPolygonTiling/TipExclusion.lean)

The direction circle has total angular measure 2π. At any point, a finite tiling partitions the incident directions up to rays of measure zero. Each triangle vertex contributes its angle. A tile passing straight through the point contributes π. Counting all three vertex labels gives the angle equations at each actual vertex of the dissection. [Local angular measure](RegularPolygonTiling/LocalAngles.lean) · [Corner measure](RegularPolygonTiling/PolygonCornerAngle.lean) · [Vertex weights](RegularPolygonTiling/LocalVertexWeights.lean)

For an irregular tiling, the three angle labels have different multiplicities somewhere for each pair of labels. Equality of their global counts and the local angle equations force a pair of vertex rows independent modulo the triangle-angle sum. Solving the resulting rational system gives the three angles. Sorting the labels of every triangle together and clearing the denominators produces the normalized key used in the finite search. The rank argument specializes Laczkovich’s 1998 Lemma 10, used in his 2012 Lemma 3.2. [Incidence rank](RegularPolygonTiling/IncidenceRank.lean) · [Rationality and normalization](RegularPolygonTiling/RationalIncidence.lean) · [1998 paper](https://doi.org/10.1007/PL00009359)

In a regular tiling, two angle labels have the same counts at every vertex. The local vertex equations and the global counts force the third angle to be 2π/n or π−2π/n. Its cosine is irrational at every allowed order by Niven’s theorem. Pairwise commensurable sides would make that cosine rational by the cosine law. To derive the metric alternative, the draft follows marked tile edges along collinear runs and counts starts and ends at their actual vertices. The boundary of each polygon side forces an exceptional vertex or an outgoing run. At most two exceptional vertices are available, excluding a side length outside the cone generated by the other two. The resulting side relations force the paired sides to agree. The two possibilities are the centre fan and the excluded tip. [Regular vertex equations](RegularPolygonTiling/RegularVertexAngles.lean) · [Side-length proof](RegularPolygonTiling/RegularMetric.lean)

For irregular congruent tilings the 21 exceptional orders are now classified without a corner multiplicity bound. A pair of vertex equations generates 4,289 normalized candidates. Conjugating the area identity leaves 92. A corner test and vertex-count balance remove five. The remaining 87 consist of the two canonical shapes and the isosceles tip at each order, the 17 original exceptional triples and seven additional triples. A strictly positive quadratic row excludes each of the seven. The bounded-order search handles all other allowed orders through 420. The all-order proof handles the orders above 420 by applying the conjugated angle equations at one original polygon vertex. [Finite classification](Solution.lean) · [Vertex enumeration](RegularPolygonTiling/CapFreeIncidence.lean) · [Seven obstructions and the two order-60 certificates](RegularPolygonTiling/ExtraAreaObstructions.lean) · [Regular boundary routing](RegularPolygonTiling/PolygonSideFans.lean)

For an irregular tiling with at least 421 sides, rational tile angles put every edge direction on a finite angle grid. Conjugating its real cyclotomic coordinates preserves each tile's orientation. A signed edge angle telescopes on each supporting line, even if the transformation reverses the order of intermediate vertices. Comparing the tiles with the centre fan gives the conjugate equation at vertex zero. Modular tests force at most two tile angles at that vertex. Their angle sum gives one of three cases. If a tile angle equals half the polygon angle, global vertex counts reduce its smaller companion to five possibilities. Residue tests then leave the two claimed shapes. [Transformed triangles](RegularPolygonTiling/TileImages.lean) · [Boundary current](RegularPolygonTiling/TriangleCurrents.lean) · [First corner](RegularPolygonTiling/FirstCornerConjugacy.lean) · [Large-order classification](RegularPolygonTiling/OneCornerLaw.lean)

The main statement file specifies the Euclidean polygon, congruence, disjoint interiors, angle counts and the 17 angle triples. A separate statement file displays the integer coefficient matrices. [Boundary matrices](BoundaryChallenge.lean) · [Boundary comparator](boundary-comparator.json) The Solution includes the finite search and the integral row-combination proofs. The finite search uses closed Lean decisions by polygon order, with separate checks for the 21 exceptional orders. The area argument eliminates the side scale, evaluates the resulting sine equation at a primitive root, and takes weighted sums over its powers to derive all 65 integer rows. The statement and solution modules declare the same theorem names and types along separate import paths. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Scope and provenance](formalization.yaml)

Lean, Comparator and NanoDa have not been run for this draft. A future mechanical review can use the committed toolchain and dependency manifest with `lake build` and the registry’s Comparator workflow. The runtime of the large per-order kernel checks remains unmeasured, including the cap-free search through order 420.

## Independent arithmetic replay

The optional Python computations are independent checks on the finite part. Lake reads the checked-in Lean coefficient data directly. From the repository root, with Python 3.10 or later, run

```sh
python -m pip install -r scripts/requirements.txt
python scripts/regular_polygon_checker.py
python scripts/verify_angle_search.py
python scripts/export_certificates.py --check
python scripts/verify_area_weights.py
python scripts/verify_cap_free.py
c++ -O3 -std=c++17 scripts/verify_large_orders.cpp -o /tmp/verify_polygon_orders
/tmp/verify_polygon_orders
```

The corner and Galois conditions leave 24 extra candidates and six integer separation directions exclude seven. Positive row combinations exclude 13 of the remaining cases. Three pentagon cases and one decagon case use separate contradictions. The Fourier replay checks 74 integer coefficient identities across 26 masks. The cap-free replay independently regenerates the 87 surviving keys.

The C++ replay covers the 396 orders from 25 through 420 and checks 7,670,764 keys, of which 1,194 survive. Orders 30 and 42 occur in both replays. Removing their duplicate counts gives the totals in the table.
