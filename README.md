# Congruent triangular tilings of regular polygons, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-regular-polygon-tiling/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Join the center of a regular polygon to each vertex and the sectors form a tiling by congruent isosceles triangles. Bisect each sector from the center and the halves form a tiling by congruent right triangles.

Miklós Laczkovich asked whether any other triangle shapes can tile a regular polygon by congruent copies. The Lean proof gives the classification for **every regular polygon other than the equilateral triangle, square and regular hexagon**. [Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source and build](docs/paper/README.md) · [Laczkovich, §3](https://doi.org/10.1007/s00454-012-9404-x)

![Two diagrams of a regular pentagon. On the left, lines from the center to the vertices form the center fan. On the right, lines from the center to the side midpoints bisect the sectors.](docs/figures/pentagon-fans.png)

*The highlighted tiles show the isosceles triangle of the center fan and the right triangle of the half-fan.*

## The classification

Let $n\ge 3$ with $n\notin\{3,4,6\}$. A triangle shape tiles the regular $n$-gon by congruent copies exactly when its angle triple, in units of $\pi$, is a permutation of either

$$
\left(\frac12-\frac1n,\frac12-\frac1n,\frac2n\right)
\qquad\text{or}\qquad
\left(\frac12-\frac1n,\frac1n,\frac12\right).
$$

The center fan and half-fan realize the respective triples with $n$ and $2n$ tiles.

## The square and regular hexagon

![A square divided into two rectangles and cut along their diagonals. A regular hexagon divided into three rhombi and cut along their long diagonals.](docs/figures/exceptional-tilings.png)

The square uses right triangles with leg ratio $1{:}2$. The regular hexagon uses triangles with angles $30^\circ,30^\circ,120^\circ$. Each construction extends to infinitely many tile shapes by varying the strip width in the square or in each rhombus of the hexagon. [Constructions in the manuscript](docs/paper/main.pdf)

## Definitions

The polygon is the convex hull of equally spaced points on the unit circle in $\mathbb R^2$. A tiling is a finite family of triangles congruent to a common nondegenerate prototype, with disjoint interiors and union equal to the polygon. Tile vertices may meet the interiors of adjoining tile edges.

```lean
def AllowedOrder (n : ℕ) : Prop := 3 ≤ n ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6

def Canonical (n : ℕ) (s : List ℝ) : Prop :=
  s.Perm (central n) ∨ s.Perm (halfCentral n)
```

`Realizes n s` says that a triangle with angle list `s`, up to permutation, tiles the regular `n`-gon by congruent copies. [Lean definitions](RegularPolygonTiling/Defs.lean)

## Results

[Challenge](Palomar/Challenge.lean) states the targets in Mathlib's vocabulary. [Solution](Palomar/Solution.lean) gives the corresponding proofs. The principal statements are in the namespace `RegularPolygonTiling`. [Statement alignment](Palomar/formalization.yaml)

| Declaration | Statement |
| --- | --- |
| `regular_polygon_classification` | At every allowed order, `Realizes n s ↔ Canonical n s`. |
| `classification_to_420` | The classification holds through the cutoff of Laczkovich's 2012 theorem. |
| `finite_irregular_classification` | At each order in the published reduction, every irregular congruent tiling has canonical angles. |
| `regular_center_shape` | When a pair of angle labels has equal multiplicities at every vertex, the tile has the center-fan shape. |
| `sectorTileCounts` | The center fan and half-fan give congruent tilings with $n$ and $2n$ tiles at every order $n\ge3$. |
| `canonicalRealizes` | Both canonical shapes tile the polygon for every $n\ge3$. |
| `polygon_area` | The area of the regular polygon of circumradius one is $n\sin(2\pi/n)/2$. |

## Proof outline

In a regular tiling, the matched counts of angle labels constrain how marked tile sides can continue along each other. The resulting side-length constraint fixes the tile angles. In an irregular tiling, independent vertex equations and the triangle angle sum give rational angles.

A cyclotomic automorphism sends the polygon vertices to a star polygon. Summing the signed angles of the transformed edges gives a fractional-part equation at one corner. This bounds the number of tile angles there and restricts the possible triples. Through order 420, the vertex equations give a finite list, and area and vertex balance exclude exceptional triples. Above order 420, the half-corner case reduces to integer coefficient equations and modular restrictions.

| Stage | Lean |
| --- | --- |
| Sector constructions and polygon area | [SectorFan](RegularPolygonTiling/SectorFan.lean), [PolygonArea](RegularPolygonTiling/PolygonArea.lean) |
| Marked-side routing for regular tilings | [MismatchRouting](RegularPolygonTiling/MismatchRouting.lean), [RegularMetric](RegularPolygonTiling/RegularMetric.lean) |
| Rational angles and the conjugate corner | [RationalIncidence](RegularPolygonTiling/RationalIncidence.lean), [FirstCornerConjugacy](RegularPolygonTiling/FirstCornerConjugacy.lean), [UniformCornerCap](RegularPolygonTiling/UniformCornerCap.lean) |
| Finite enumeration and exceptional shapes | [BoundedOrders](RegularPolygonTiling/BoundedOrders.lean), [ExtraAreaObstructions](RegularPolygonTiling/ExtraAreaObstructions.lean), [DecagonIncidence](RegularPolygonTiling/DecagonIncidence.lean) |
| Uniform argument for larger orders | [FrozenAngles](RegularPolygonTiling/FrozenAngles.lean), [OneCornerLaw](RegularPolygonTiling/OneCornerLaw.lean) |

## Prior work

Laczkovich's 2012 Theorem 3.4 classifies regular congruent tilings and settles the full conjecture for $n>420$. Lemma 3.2 gives rational angles for irregular congruent tilings of regular polygons, and Lemma 3.5 excludes the isosceles tip with angles $(1/n,1/n,1-2/n)$ at every allowed order. [Congruent tilings, §3](https://doi.org/10.1007/s00454-012-9404-x)

His 2021 Theorem 1.1 applies to tilings by similar triangles with rational angles. For $n\ge25$ with $n\ne30,42$, the possible shapes are the center fan, the half-fan, and the isosceles tip. Combined with the 2012 results for congruent tilings, this leaves the orders $5,7,8,\ldots,24,30,42$. [Irregular tilings, Theorem 1.1](https://doi.org/10.1007/s00454-021-00297-1)

Lean proves the cases in that reduced list. The all-orders proof establishes the finite range through 420 and handles larger orders by conjugacy at one corner. [Finite order list](RegularPolygonTiling/Defs.lean) · [Lean classification](Palomar/Solution.lean)

## Verification

Lean and Mathlib are pinned at `v4.35.0-rc2`. The proof library and Solution build and pass the axiom audit. Comparator checks the standalone Challenge against the Solution. [Verification guide](docs/verification.md)

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
RegularPolygonTiling/  geometric constructions, arithmetic certificates, and proofs
Palomar/              Challenge, Solution, Comparator configuration, and metadata
docs/                 verification guide, figures, and credits
docs/paper/           manuscript PDF and LaTeX source
scripts/              axiom audit, definition sync, and arithmetic replays
```

## Credits

The-Anh Vu-Le directs the work. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
