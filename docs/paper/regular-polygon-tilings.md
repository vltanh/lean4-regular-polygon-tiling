# Congruent triangular tilings of regular polygons

**Claim.** For every integer \(N\ge 3\) other than \(3,4,6\), exactly two similarity classes of triangles can tile the regular \(N\)-gon by finitely many congruent copies. Joining the center to the vertices gives the first shape. Bisecting each resulting isosceles triangle from the center gives the second. Arbitrary numbers of tiles and vertices on the sides of adjoining tiles are allowed.

Miklós Laczkovich proposed this conclusion in 2012 after proving it for \(N>420\). The proof combines published reductions with an exact finite computation. In Lean, the classification assumes the reduction to rational angle data and the existence of a longer boundary edge in the exceptional decagon.

## Sector construction, area and boundary lengths

Write \(v_i=(\cos(2\pi i/n),\sin(2\pi i/n))\) and let \(e_i\) be the unit vector
pointing to the midpoint of the arc from \(v_i\) to \(v_{i+1}\). Every vertex
satisfies \(e_i\cdot v_j\leq \cos(\pi/n)\), with equality at both endpoints of
the chord. The centre belongs to the polygon because the sum of the unit-circle
vertices vanishes. Given a point of the convex hull, choose \(i\) maximizing
\(e_i\cdot x\). The two neighboring normals give
\(\det(v_i,x)\geq0\) and \(\det(x,v_{i+1})\geq0\). Dividing by
\(\det(v_i,v_{i+1})=\sin(2\pi/n)>0\) gives its two nonnegative coordinates in
that sector. The supporting chord bounds their sum by one. Interiors belonging
to different maximizers can meet only if two distinct linear functionals agree
on an open set, which is impossible. The sectors therefore form a tiling with
exactly \(n\) pieces. A sector splits along the median according to which of
the two coordinates is larger. This gives the tiling with exactly \(2n\) pieces.
The cosine law at the three Cartesian vertices identifies the two angle triples.

A triangle has Lebesgue area equal to half the absolute determinant of its edge
vectors. The boundaries of finitely many triangles have area zero. Applying
additivity to the fan gives \(n\sin(2\pi/n)/2\) for the polygon of circumradius
one. Applying additivity to a general tiling gives its tile count times the
prototype area. The common sine-rule scale is the product of its three side
lengths divided by twice its area. A polygon edge is an exposed face of its
convex hull. Intersecting each tile
with its supporting line gives a whole tile edge, a vertex, or the empty set.
If two exposed tile edges overlapped in positive length, a separating linear
functional for the two open triangle interiors would be constant along their
common line. Its normal would be proportional to the supporting normal, even
though both triangles lie on the same side, a contradiction. Pulling back
along the affine parametrization of the polygon side therefore partitions
the unit interval up to finitely many endpoints. Adding lengths gives integer
counts for whole tile sides. Combined with the area obstruction this rules out
the exceptional catalogue apart from the decagon triple. For that triple,
`DecagonMarkedSide` supplies a tile with a segment longer than the shortest
side of the prototype on one polygon edge. Including that tile in the length
sum forces a positive count for a longer side.

## Published reductions

Write all angles in units of \(\pi\), and put \(\delta=1-2/N\). The two constructions give angle triples \((\delta/2,\delta/2,2/N)\) and \((\delta/2,1/N,1/2)\). These shapes are distinct for the stated orders.

A triangular tiling is called regular if some pair of angle labels has equal multiplicities at every vertex. Laczkovich proved that the only possible shape for a regular congruent tiling at these polygon orders is the first of the two shapes. His Lemma 3.2 gives rational angles for any irregular congruent tiling of a regular polygon. His Lemma 3.5 excludes the shape \((\delta,1/N,1/N)\) for all the orders under consideration. The conjecture appears immediately after the proof of Theorem 3.4. [Laczkovich, 2012, §3](https://doi.org/10.1007/s00454-012-9404-x)

For \(N\ge25\), apart from 30 and 42, Laczkovich's later Theorem 1.1 restricts the possible rational triangle shapes even in a similar-triangle tiling to these three listed shapes. The finite verification concerns the orders \(5,7,8,\ldots,24,30,42\). The same paper proves that at most two tile angles meet at each original polygon corner and supplies the Galois condition used below. [Laczkovich, 2021, Theorems 1.1–1.2 and Lemma 1.10](https://doi.org/10.1007/s00454-021-00297-1)

## Bounding the list of shapes

Suppose an additional shape admits an irregular congruent tiling. At a polygon corner either one tile angle equals \(\delta\), two equal angles have size \(\delta/2\), or two different angles sum to \(\delta\) and the third equals \(1-\delta\). Consequently some angle \(A\) is in \(\{\delta,\delta/2,1-\delta\}\). Label the remaining two angles \(B\le C\). At a tiling vertex record their three multiplicities \((p,q,r)\). The angle sum at this vertex, counting tile corners, is \(\sigma\in\{\delta,1,2\}\). The value 1 includes vertices where another tile presents a straight side.

Across all vertices the totals of the three multiplicities are equal, as each tile uses each of the three labels once. Irregularity implies that \(q\ne r\) somewhere, so \(q<r\) somewhere. At this vertex \(C\ge(1-A)/2\), giving the finite bounds

\[
0\le p\le\lfloor2/A\rfloor,\qquad
0\le q<r\le\lfloor4/(1-A)\rfloor,\qquad
B=\frac{pA+r(1-A)-\sigma}{r-q}.
\]

The checker enumerates these triples, keeping \(0<B\le C=1-A-B\). It removes the three shapes already accounted for in the published reductions.

For each shape let \(d\) be the least common denominator of \(A,B,C,1/N\). For every \(k\) coprime to \(d\) with \(\{k/N\}<1/2\), the sum \(\{kA\}+\{kB\}+\{kC\}\) must be 1. For any possible corner counts the weighted sum of the three fractional parts must be \(1-2\{k/N\}\). These are the necessary conditions in Lemma 1.10. For angle-count balance, take the sums of the vectors \((r-p,r-q)\) over every possible assignment to the \(N\) corners. At least one such sum must lie in the nonnegative real cone of vectors \((p-r,q-r)\) from vertices of angle sum 1 or 2. Membership in this planar cone is tested by considering at most two generators. This retains a superset of the realizable shapes.

The Lean proof tests the angle-count constraint using integer separation directions. For an integer direction \((x,y)\), assign each vertex the score \(x(p-r)+y(q-r)\). The total score must be zero. A direction giving every possible original corner a positive score and every possible other vertex a nonnegative score excludes the shape. After the corner and conjugacy tests, the directions \((1,2),(1,0),(3,1),(-4,3),(-1,0),(1,-3)\) exclude precisely the candidates excluded by the cone test. Its soundness for every input follows from the score sum.

The [catalogue](../../RegularPolygonTiling/Defs.lean) lists the surviving triples for the
pentagon and for orders 9, 10, 12, 14, 18, 20, 24, 30 and 42.

## The boundary and area test

Choose \(D\) divisible by \(N\) and twice the denominators of the three angles. Set \(\theta=2\pi/D\) and \(x=2\cos\theta\). Rescale the tile so that its side lengths are \(s_i=\sin(j_i\theta)/\sin\theta\), where \(j_i=D A_i/2\) and the angles \(A_i\) are in ascending order. The sine ratios are polynomials in \(x\) by the Chebyshev recurrence. Each polygon side decomposes into full tile sides. Hence its length is \(L=u s_1+v s_2+w s_3\), where \(u,v,w\) are nonnegative integers and \(L>0\).

The polygon has area \(N L^2\cot(\pi/N)/4\). The tile has area \(s_1s_2s_3\sin\theta/2\). Thus its number of copies is

\[
m=H L^2,\qquad
H=\frac{N(1+\cos(2\pi/N))}
{2\sin^2\theta\,[\sin(2\pi/N)/\sin\theta]\,s_1s_2s_3}.
\]

All factors in this expression belong to \(\mathbb Q(x)\). Compute the six elements \(H s_i s_j\) for \(i\le j\) in the power basis of \(x\). Since \(m\) is an integer, each nonconstant coefficient of \(H L^2\) must vanish. Collect the resulting rational coefficient rows in a matrix \(M\). Then

\[
M (u^2,\,2uv,\,2uw,\,v^2,\,2vw,\,w^2)^{\mathsf T}=0.
\]

For the shapes outside the pentagon and decagon cases below, the kernel contains no nonzero nonnegative vector. The checker appends the normalization that the coordinates sum to 1 and performs rational Gaussian elimination for each of the 63 nonempty possible supports. This suffices because a feasible vector of minimum support has linearly independent augmented columns. Dependence would permit moving along the kernel until a positive coordinate vanished.

The Lean proof certifies the rows by evaluating an integer polynomial at the powers of a
primitive (D)-th root (z). The area identity makes the polynomial vanish at (z), hence at
every primitive (D)-th root. A mask polynomial vanishes at the other roots. Multiplication by
the mask and a row-specific integer polynomial, followed by summation over all powers of (z),
selects the coefficients with exponents divisible by (D). The resulting equation is the
corresponding row of (M) multiplied by a nonzero integer.
[Cyclotomic coefficients](../../RegularPolygonTiling/CyclotomicArea.lean)

## The pentagon and decagon configurations

For each case, the checker verifies exact row-span identities for \(M\). The table records their consequences for nonnegative \(u,v,w\).

| Polygon | Tile angles in units of \(\pi\) | Consequence |
|---|---|---|
| Pentagon | \((1,9,20)/30\) | \(v^2+w^2=0\), followed by \(19u^2=0\). |
| Pentagon | \((1,6,13)/20\) | \(v^2+w^2=0\), followed by \(-19u^2=0\). |
| Pentagon | \((1,3,6)/10\) | \(uw=vw=0\) and \(-u^2+2uv+4v^2+5w^2=0\). |
| Decagon | \((1,2,7)/10\) | \(2uw+v^2+3w^2=0\), so \(v=w=0\). |

The first two rows contradict \(L>0\). In the third, \(w>0\) would force \(u=v=0\) and then \(w=0\). For \(w=0\) the equation gives \((u-v)^2=5v^2\), whose only integer solution is \(u=v=0\).

For the decagon, the relation holds for each polygon side. Thus every boundary tile edge has the shortest length, opposite the \(18^\circ\) angle. Each \(144^\circ\) polygon corner contains at most two tile angles, and the only possible sum is \(18^\circ+126^\circ\). Both tiles at this corner contribute a boundary edge. The tile meeting it at \(18^\circ\) has only the two longer sides incident to that vertex, giving a contradiction.

The finite obstruction combines with the geometric reductions to give the classification. The exact arithmetic can be replayed with `python3 scripts/regular_polygon_checker.py` from the repository root.
