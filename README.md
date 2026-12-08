# Congruent triangular tilings of regular polygons, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Which triangles can tile a regular polygon by congruent copies? Joining the center to the vertices
gives an isosceles triangle. Bisecting each of these sectors from the center gives a right triangle.
Miklós Laczkovich conjectured that these are the only similarity classes for every regular polygon
other than the equilateral triangle, square and regular hexagon.

The Lean formalization constructs both tilings, computes the polygon area, and rules out the
exceptional candidates apart from the triangle with angles 18°, 36° and 126° in the decagon.
The full classification assumes the reduction from actual tilings to rational angle data and
the existence of a longer boundary tile edge in a putative tiling of that decagon.
[Proof manuscript](docs/paper/regular-polygon-tilings.md)

## Definitions

The polygon is the convex hull of equally spaced vertices on the unit circle in `ℝ × ℝ`.
A tiling is a finite family of triangles congruent to a common prototype, with pairwise disjoint
interiors and union equal to the polygon. A tile vertex may lie in the interior of another
tile's edge. The prototype must be nondegenerate, and its angles are measured in units of `π`.

For a polygon with `n` sides, the two standard triples are
`(1/2 − 1/n, 1/2 − 1/n, 2/n)` and `(1/2 − 1/n, 1/n, 1/2)`. The predicate
`Canonical n s` says that the angle list `s` is a permutation of one of these triples.
[Shared definitions](RegularPolygonTiling/Defs.lean)

## Statements

[Challenge](Palomar/Challenge.lean) imports Mathlib and states the theorems in the same vocabulary
as the library. [Solution](Palomar/Solution.lean) supplies their proofs.

```lean
theorem conditionalClassification (angleReduction : GeometricAngleReduction)
    (decagon : DecagonMarkedSide)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s
```

| Theorem | In words |
| --- | --- |
| `angleAlternatives` | At the orders in `finiteOrders`, the rational angle and vertex-count conditions leave the standard shapes, the isosceles tip or a candidate in the explicit catalogue. |
| `catalogueSize` | The catalogue has the stated cardinality and no duplicate keys. |
| `noBoundaryCounts` | The listed quadratic systems rule out nonnegative integer side counts of positive total, subject to the longer-edge condition in the exceptional decagon. |
| `noTrigonometricCounts` | The real sine and area equation rules out those counts under the same decagon condition. |
| `sectorShapesDistinct` | The sector is acute and its half has a right angle, so their angle triples are distinct. |
| `sectorTileCounts` | The central fan has `n` congruent tiles and its midpoint subdivision has `2n`. |
| `canonicalRealizes` | Both canonical triples are realized by congruent tilings for every `n ≥ 3`. |
| `polygon_area` | The area of the regular polygon of circumradius one is `n sin(2π/n)/2`. |
| `exceptional_impossible_except_decagon` | An actual tiling cannot realize a catalogue entry other than the exceptional decagon. |
| `classification_up_to_decagon` | Under the angle reduction, the exceptional decagon is the only noncanonical possibility. |
| `conditionalClassification` | Under the angle reduction and the marked decagon side hypothesis, a triangle shape tiles the polygon exactly when it is a sector or half-sector shape. |

`GeometricAngleReduction` takes a nonstandard tiling to a normalized rational triple at an order
in `finiteOrders`. It includes the angle-count and conjugacy conditions and the exclusion of the
tip. `DecagonMarkedSide` supplies an actual tile whose intersection with a decagon side is longer
than its shortest edge.

## How the proof works

At a polygon corner, the angle sum fixes one of the tile angles to the corner angle, half of it,
or its supplement in units of `π`. The total count of each angle label is the same across the
tiling. At a vertex where the remaining labels have unequal multiplicities, one linear equation
therefore determines the remaining angles from bounded integer counts. The finite search tests
corner counts, conjugacy and integer linear inequalities on the vertex counts. Lean checks the
search in batches indexed by polygon order and the residue of one witness count.
[Angle search](RegularPolygonTiling/AngleSearch.lean)

The sector fan gives exact coverage and pairwise disjoint interiors. Splitting each sector
at its side midpoint gives the right triangles. A supporting line along a polygon side
meets a tile in a whole edge or in a set of length zero. Summing those edge lengths gives
the polygon side length. [Sector fan](RegularPolygonTiling/SectorFan.lean),
[supporting edges](RegularPolygonTiling/SupportingEdges.lean)

For each remaining candidate, the law of sines expresses all tile sides as a common scale times
the sines of the tile angles. Eliminating that scale from the chord and area formulas gives an
equation in the boundary counts. Expressing the sines at a primitive root of unity and summing
weighted conjugates gives quadratic equations with integer coefficients. Exact row combinations
then contradict the nonnegative side counts. In the exceptional decagon the marked edge
forces a positive count of a longer side. [Trigonometric reduction](RegularPolygonTiling/TrigonometricArea.lean),
[cyclotomic rows](RegularPolygonTiling/CyclotomicArea.lean),
[integer obstructions](RegularPolygonTiling/Obstructions.lean)

## Prior work

Laczkovich proved the classification for `n > 420` and posed the conjecture for the remaining
orders in 2012. Section 3 of that paper proves the rationality of the angles in an irregular
congruent tiling and excludes the isosceles tip where the conjecture applies.
[*Tilings of Convex Polygons with Congruent Triangles*](https://doi.org/10.1007/s00454-012-9404-x)

His 2021 paper treats tilings by similar triangles and supplies the large-order restriction, the
corner bound and the conjugacy condition used in the manuscript. These reductions leave the orders
`5`, `7` through `24`, `30` and `42` for the finite search.
[*Irregular Tilings of Regular Polygons with Similar Triangles*](https://doi.org/10.1007/s00454-021-00297-1)

## Verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The axiom audit covers the library and Solution,
including private proofs. Comparator uses the [configuration](Palomar/comparator.json) with
NanoDa enabled and needs Bubblewrap. The registry metadata is in
[formalization.yaml](Palomar/formalization.yaml).

The Python scripts replay the finite angle search and certificate arithmetic independently of Lean.
After installing `scripts/requirements.txt`, run them from the repository root.

```sh
python3 scripts/regular_polygon_checker.py
python3 scripts/verify_angle_search.py
python3 scripts/export_certificates.py --check
python3 scripts/verify_area_weights.py
```

## Layout

```text
Palomar/                     Challenge, Solution, Comparator configuration and registry metadata
RegularPolygonTiling/        Definitions and proofs
  Defs.lean                   Definitions shared with the Challenge
  AngleSearch.lean            Bounded angle enumeration and verification
  Catalogue.lean, Data.lean   Certificate catalogue and its correspondence with the statements
  TrigonometricArea.lean      The sine equation and its reduction to roots of unity
  CyclotomicArea.lean         Derivation of the integer coefficient rows
  Obstructions.lean          Contradictions for the boundary counts
  SectorFan.lean              The sector tilings and their exact tile counts
  SectorAngles.lean           The canonical angle triples
  TilingArea.lean             Triangle areas and area additivity
  SupportingEdges.lean        Decomposition into whole boundary edges
  DecagonEdge.lean            The marked side of the exceptional decagon
  Classification.lean         The conditional geometric argument
docs/paper/                  Proof manuscript
scripts/                     Axiom audit, definition sync and arithmetic replays
```

## Credits

The-Anh Vu-Le directed the work. [Credits](docs/CREDITS.md)

## License

Apache-2.0. [License](LICENSE)
