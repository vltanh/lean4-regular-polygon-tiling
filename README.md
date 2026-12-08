# Congruent triangular tilings of regular polygons

[![Lean Action CI](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

## The question

Join the center of a regular pentagon to its vertices and you get a tiling
by identical isosceles triangles. Bisect each triangle from the center and
you get a tiling by identical right triangles. Both constructions work for
every regular polygon.

**Can any other triangle shape tile a regular polygon by congruent copies?**

Miklós Laczkovich proved the classification for polygons with more than
420 sides and posed the conjecture for the remaining orders. The Lean
development proves that the center fan and half-fan give all the shapes
when the polygon is neither an equilateral triangle, a square, nor a
regular hexagon. [Manuscript (PDF)](docs/paper/main.pdf) · [Markdown source](docs/paper/regular-polygon-tilings.md) · [Laczkovich, §3](https://doi.org/10.1007/s00454-012-9404-x)

![A regular pentagon tiled by joining its center to the vertices, alongside the same pentagon with each sector bisected from the center.](docs/figures/pentagon-fans.png)

## Results

A tiling is a finite family of triangles congruent to a common nondegenerate
prototype, with disjoint interiors and union equal to the polygon. A tile
vertex may lie in the interior of another tile's edge. Angles are measured
in units of $\pi$.

| Setting | Result |
| --- | --- |
| **Center fan** | Joining the center to the vertices gives $n$ triangles with angles $(1/2-1/n,1/2-1/n,2/n)$. |
| **Half-fan** | Bisecting each sector gives $2n$ right triangles with angles $(1/2-1/n,1/n,1/2)$. |
| **Area** | A regular $n$-gon with circumradius one has area $n\sin(2\pi/n)/2$. |
| **Classification** | At every allowed order, a triangle tiles the polygon by congruent copies exactly when its angles are a permutation of a fan or half-fan triple. |

## Lean statements

The Challenge states the results using Mathlib and the geometric
definitions. The Solution proves them from the library.
[Challenge](Palomar/Challenge.lean) · [Solution](Palomar/Solution.lean) · [Statement alignment](Palomar/formalization.yaml)

| Theorem | In words |
| --- | --- |
| `sectorTileCounts`, `canonicalRealizes` | The fan and its midpoint subdivision realize the stated shapes and tile counts. |
| `polygon_area` | The polygon area is the sum of the sector areas. |
| `regular_center_shape` | If a pair of angle labels has equal counts at every vertex, the tile has the center-fan shape. |
| `classification_to_420` | The classification holds through the cutoff of Laczkovich's 2012 theorem. |
| `regular_polygon_classification` | The classification holds at every allowed order. |

## Proof outline

In a regular tiling, a pair of angle labels has equal multiplicities at
each vertex. Routes along marked sides give a side-length constraint that
fixes the angles. In an irregular tiling, the total counts of the three
labels agree. Independent vertex equations and the triangle angle sum
determine rational angles.
[Regular tilings](RegularPolygonTiling/RegularMetric.lean) · [Rational angles](RegularPolygonTiling/RationalIncidence.lean)

A cyclotomic automorphism sends the polygon vertices to a star polygon.
Summing the signed angles of transformed edges gives the fractional-part
equation at a distinguished corner. That equation bounds the number of
incident tile angles and restricts the possible triples.
[Conjugate corner](RegularPolygonTiling/FirstCornerConjugacy.lean) · [Corner bound](RegularPolygonTiling/UniformCornerCap.lean)

Through order 420, the corner equation and the vertex rows give a finite
list of candidates. Conjugated area, vertex-count balance and exact area
certificates exclude the exceptions. For the decagon, propagation of the
obtuse endpoints of the shortest boundary edges gives a contradiction at
the far corner.
[Finite search](RegularPolygonTiling/BoundedOrders.lean) · [Area certificates](RegularPolygonTiling/ExtraAreaObstructions.lean) · [Decagon](RegularPolygonTiling/DecagonIncidence.lean)

Above order 420, the coefficients of the vertex equations for the
half-corner case separate into a constant part and a term proportional to
$1/n$. Vertex balance and modular restrictions leave the fan and half-fan
shapes. [Vertex separation](RegularPolygonTiling/FrozenAngles.lean) · [Corner classification](RegularPolygonTiling/OneCornerLaw.lean)

## Layout and verification

[RegularPolygonTiling.lean](RegularPolygonTiling.lean) exports the main
proofs. The [shared definitions](RegularPolygonTiling/Defs.lean) fix the
Euclidean model. [Palomar](Palomar/) contains the Challenge, Solution,
Comparator configuration and registry metadata.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The audit checks the library
and Solution for axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Comparator checks that the Solution proves the Challenge
statements and uses Bubblewrap for isolation.
[Comparator configuration](Palomar/comparator.json)

The Python and C++ replays check the finite arithmetic independently.
Install the Python dependencies from [scripts/requirements.txt](scripts/requirements.txt).

```sh
python3 scripts/regular_polygon_checker.py
python3 scripts/verify_angle_search.py
python3 scripts/export_certificates.py --check
python3 scripts/verify_area_weights.py
python3 scripts/verify_cap_free.py
c++ -std=c++17 -O3 scripts/verify_large_orders.cpp -o /tmp/verify_large_orders
/tmp/verify_large_orders
```

[Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
