# Congruent triangular tilings of regular polygons, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Which triangles tile a regular polygon by congruent copies? Joining the center to the vertices
gives an isosceles triangle. Bisecting each sector from the center gives a right triangle.
Miklós Laczkovich conjectured that these are the only similarity classes for every regular polygon
other than the equilateral triangle, square and regular hexagon.

The Lean development proves both constructions, the area formula, and the classification.
The irregular tiling argument uses the angles at one polygon corner of a conjugated
dissection. [Proof manuscript](docs/paper/regular-polygon-tilings.md)

## Definitions

The polygon is the convex hull of equally spaced vertices on the unit circle in `ℝ × ℝ`.
A tiling is a finite family of triangles congruent to a common nondegenerate prototype, with
pairwise disjoint interiors and union equal to the polygon. A tile vertex may lie in the
interior of another tile's edge. Angles are measured in units of `π`.

For a polygon with `n` sides, the canonical triples are
`(1/2 − 1/n, 1/2 − 1/n, 2/n)` and `(1/2 − 1/n, 1/n, 1/2)`. The predicate
`Canonical n s` says that the angle list `s` is a permutation of one of these triples.
[Shared definitions](RegularPolygonTiling/Defs.lean)

## Statements

[Challenge](Palomar/Challenge.lean) imports Mathlib and states the classification and its
supporting results. [Solution](Palomar/Solution.lean) uses the library proofs.

```lean
theorem regular_polygon_classification (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) :
    Realizes n s ↔ Canonical n s
```

| Theorem | In words |
| --- | --- |
| `canonicalRealizes` | The sector and half-sector shapes tile every regular polygon with at least three sides. |
| `polygon_area` | The area of the unit-circumradius regular polygon is `n sin(2π/n)/2`. |
| `regular_tiling_angle_law` | An actual regular tiling at an allowed order has the canonical angles. |
| `classification_to_420` | The classification holds at the allowed orders up to the cutoff of Laczkovich's 2012 theorem. |
| `regular_polygon_classification` | A triangle shape tiles an allowed regular polygon exactly when it is canonical. |

## How the proof works

The center fan covers the polygon by congruent triangles with disjoint interiors. A midpoint
subdivision gives the right triangles. Area additivity gives the polygon area, and supporting
lines give a decomposition of each polygon side into whole tile edges.
[Sector fan](RegularPolygonTiling/SectorFan.lean), [supporting edges](RegularPolygonTiling/SupportingEdges.lean)

In a regular tiling, a pair of angle labels has equal multiplicities at every vertex. Directed
routes along marked tile sides give a side-length constraint, which fixes the angle triple.
In an irregular tiling, summing vertex rows gives the same total for each angle label. Independent
rows, together with the triangle angle sum, determine rational tile angles.
[Regular tilings](RegularPolygonTiling/RegularMetric.lean), [rational angles](RegularPolygonTiling/RationalIncidence.lean)

The tile edges lie on a common direction grid. A cyclotomic automorphism maps the polygon
vertices to a star polygon. Summing the signed angles of the transformed edges gives the
fractional-part equation at a distinguished corner and bounds its incident tile angles.
[Conjugate corner](RegularPolygonTiling/FirstCornerConjugacy.lean), [corner bound](RegularPolygonTiling/UniformCornerCap.lean)

Up to order 420, the corner equation and the vertex rows give a finite list of angle triples.
Conjugated area, vertex-count balance and exact area certificates exclude exceptional triples.
In the decagon case, the obtuse endpoints of the shortest tile edges propagate along a polygon
side and cannot fit at the far corner.
[Finite search](RegularPolygonTiling/BoundedOrders.lean), [decagon](RegularPolygonTiling/DecagonIncidence.lean)

Above order 420, the vertex equations for a half-corner angle separate into constant and linear
coefficients. Vertex balance and modular restrictions give the canonical triples.
[Vertex separation](RegularPolygonTiling/FrozenAngles.lean), [corner classification](RegularPolygonTiling/OneCornerLaw.lean)

## Prior work

Laczkovich proved the classification for `n > 420` and posed the conjecture for the remaining
orders in 2012. His work on tilings by similar triangles supplies the incidence-rank, corner
and conjugacy arguments used in the manuscript.
[*Tilings of Convex Polygons with Congruent Triangles*](https://doi.org/10.1007/s00454-012-9404-x),
[*Tilings of Polygons with Similar Triangles II*](https://doi.org/10.1007/PL00009359),
[*Irregular Tilings of Regular Polygons with Similar Triangles*](https://doi.org/10.1007/s00454-021-00297-1)

## Verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The audit covers the library and Solution,
including private declarations. Comparator uses the [configuration](Palomar/comparator.json)
with NanoDa enabled and needs Bubblewrap. Registry metadata is in
[formalization.yaml](Palomar/formalization.yaml).

The arithmetic replays use the dependencies in `scripts/requirements.txt`. Run them from the
repository root.

```sh
python3 scripts/regular_polygon_checker.py
python3 scripts/verify_angle_search.py
python3 scripts/export_certificates.py --check
python3 scripts/verify_area_weights.py
python3 scripts/verify_cap_free.py
c++ -std=c++17 -O3 scripts/verify_large_orders.cpp -o /tmp/verify_large_orders
/tmp/verify_large_orders
```

## Layout

```text
Palomar/                     Challenge, Solution, Comparator and registry metadata
RegularPolygonTiling/        Definitions and proofs
  Defs.lean                   Definitions shared with the Challenge
  SectorFan.lean              Constructed tilings
  RegularMetric.lean          Regular tilings
  RationalIncidence.lean      Rational angles in irregular tilings
  BoundedOrders.lean          Finite angle certificates
  ExtraAreaObstructions.lean  Cyclotomic area certificates
  FirstCornerConjugacy.lean   Large-order conjugation argument
docs/paper/                  Proof manuscript
scripts/                     Axiom audit, definition sync and arithmetic replays
```

## Credits

The-Anh Vu-Le directed the work. [Credits](docs/CREDITS.md)

## License

Apache-2.0. [License](LICENSE)
