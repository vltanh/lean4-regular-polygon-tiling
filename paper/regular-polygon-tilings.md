# Congruent triangular tilings of regular polygons

**Claim.** For every integer \(N\ge 3\) other than \(3,4,6\), exactly two similarity classes of triangles can tile the regular \(N\)-gon by finitely many congruent copies. Joining the center to the vertices gives the first shape. Bisecting each resulting isosceles triangle from the center gives the second. Arbitrary numbers of tiles and vertices on the sides of adjoining tiles are allowed.

Miklós Laczkovich proposed this conclusion in 2012 after proving it for \(N>420\). The Lean draft combines marked-side routing, exact finite enumeration and a uniform conjugation argument for the infinite range. Independent Python, SymPy and C++ replays verify the finite arithmetic. The Lean source remains uncompiled and awaits independent mathematical review.

## Construction and area in the Lean draft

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
lengths divided by twice its area. A polygon edge is an exposed face of its convex hull. Intersecting each tile
with its supporting line gives a whole tile edge, a vertex, or the empty set.
If two exposed tile edges overlapped in positive length, a separating linear
functional for the two open triangle interiors would be constant along their
common line. Its normal would be proportional to the supporting normal, even
though both triangles lie on the same side, a contradiction. Pulling back
along the affine parametrization of the polygon side therefore partitions
the unit interval up to finitely many endpoints. Adding lengths gives integer
counts for whole tile sides. Combined with the area obstruction this directly
rules out sixteen angle triples. For the exceptional decagon, marking the obtuse
endpoint of each shortest boundary edge gives the remaining contradiction,
as described below. The Lean draft also counts the three labelled vertices
directly, obtaining one occurrence per label per tile. For irregular tilings,
the local vertex equations and these global counts force two incidence rows
independent modulo the triangle-angle sum. The three equations determine
rational tile angles, which are then normalized by clearing their common
denominator. For regular tilings the vertex counts force the unpaired angle
to equal the polygon corner or its supplement. The cosine law and Niven's
theorem then exclude pairwise commensurable tile sides. The marked-edge routing argument derives the metric alternative from the
actual dissection. Searching arbitrary corner multiplicities at each of the 415
allowed orders through 420 then completes the finite range. For orders above
420 the proof uses the conjugate geometry at one original corner, as described below.

## Published reductions

Write all angles in units of \(\pi\), and put \(\delta=1-2/N\). The two constructions give angle triples \((\delta/2,\delta/2,2/N)\) and \((\delta/2,1/N,1/2)\). These shapes are distinct for the stated orders.

A triangular tiling is called regular if some pair of angle labels has equal multiplicities at every vertex. Laczkovich proved that the only possible shape for a regular congruent tiling at these polygon orders is the first of the two shapes. His Lemma 3.2 gives rational angles for any irregular congruent tiling of a regular polygon. His Lemma 3.5 excludes the shape \((\delta,1/N,1/N)\) for all the orders under consideration. The conjecture appears immediately after the proof of Theorem 3.4. [Laczkovich, 2012, §3](https://doi.org/10.1007/s00454-012-9404-x)

For \(N\ge25\), apart from 30 and 42, Laczkovich's later Theorem 1.1 restricts the possible rational triangle shapes even in a similar-triangle tiling to these three listed shapes. Thus the finite verification needs the 21 orders \(5,7,8,\ldots,24,30,42\). The same paper proves that at most two tile angles meet at each original polygon corner and supplies the Galois condition used below. [Laczkovich, 2021, Theorems 1.1–1.2 and Lemma 1.10](https://doi.org/10.1007/s00454-021-00297-1)

### An independent proof of the isosceles tip exclusion

Put $\theta=\pi/n$ and $c=\cos\theta$. For a putative tip tiling, let $m>0$ count the tiles. The integer $x\ge0$ counts the two equal sides together along one polygon side and $y\ge0$ counts the long sides. Cancelling the common sine scale in the chord and area identities gives $n(x+2yc)^2=4m(1-c^2)$. Thus $Q(c)=0$ for $Q(t)=n(x+2yt)^2-4m(1-t^2)$.

Choose $j=n-2$ for odd $n$, $j=n/2-1$ for $4\mid n$, and $j=n/2-2$ for $n\equiv2\pmod4$. In the allowed orders $1<j<n-1$ and $\gcd(j,2n)=1$. Indeed $j$ is odd and $2n$ differs from a multiple of $j$ by 4, 4, or 8 in the three cases. The rational polynomial $Z^2Q((Z+Z^{-1})/2)$ vanishes at the primitive root $e^{i\theta}$. It therefore vanishes at $e^{ij\theta}$ as well. For $d=\cos(j\theta)$ this gives $Q(d)=0$, although $-c<d<c$ and
$$Q(c)-Q(d)=4(c-d)\big((ny^2+m)(c+d)+nxy\big)>0.$$
This proves the tip exclusion directly from an actual tiling. The formal angle reduction no longer assumes this step. [Lean proof](../RegularPolygonTiling/TipExclusion.lean)

## Bounding the list of shapes

Suppose an additional shape admits an irregular congruent tiling. At a polygon corner either one tile angle equals \(\delta\), two equal angles have size \(\delta/2\), or two different angles sum to \(\delta\) and the third equals \(1-\delta\). Consequently some angle \(A\) is in \(\{\delta,\delta/2,1-\delta\}\). Label the remaining two angles \(B\le C\). At a tiling vertex record their three multiplicities \((p,q,r)\). The angle sum at this vertex, counting tile corners, is \(\sigma\in\{\delta,1,2\}\). The value 1 includes vertices where another tile presents a straight side.

Across all vertices the totals of the three multiplicities are equal, as each tile uses each of the three labels once. Irregularity implies that \(q\ne r\) somewhere, so \(q<r\) somewhere. At this vertex \(C\ge(1-A)/2\), giving the finite bounds

\[
0\le p\le\lfloor2/A\rfloor,\qquad
0\le q<r\le\lfloor4/(1-A)\rfloor,\qquad
B=\frac{pA+r(1-A)-\sigma}{r-q}.
\]

The checker enumerates these triples, keeping \(0<B\le C=1-A-B\). It removes the three shapes already accounted for in the published reductions.

For each shape let \(d\) be a common denominator of \(A,B,C,1/N\). For every \(k\) coprime to \(d\) with \(\{k/N\}<1/2\), the sum \(\{kA\}+\{kB\}+\{kC\}\) must be 1. For any possible corner counts the weighted sum of the three fractional parts must be \(1-2\{k/N\}\). These are precisely the necessary conditions in Lemma 1.10. For angle-count balance, take the sums of the vectors \((r-p,r-q)\) over every possible assignment to the \(N\) corners. At least one such sum must lie in the nonnegative real cone of vectors \((p-r,q-r)\) from vertices of angle sum 1 or 2. Membership in this planar cone is tested by considering at most two generators. This retains a superset of the realizable shapes.

The Lean draft uses an alternative finite test for the same angle-count constraint. For an integer direction \((x,y)\), assign each vertex the score \(x(p-r)+y(q-r)\). The total score must be zero. A direction giving every possible original corner a positive score and every possible other vertex a nonnegative score excludes the shape. After the corner and conjugacy tests there are 24 extra shapes across the 21 orders. The six directions \((1,2),(1,0),(3,1),(-4,3),(-1,0),(1,-3)\) exclude seven and leave the same 17 as the cone test. The finite search verifies their sufficiency for this list. Its soundness for every input follows from the score sum.

The 17 extra shapes surviving these tests occur at the following orders.

| \(N\) | 5 | 9 | 10 | 12 | 14 | 18 | 20 | 24 | 30 | 42 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Shapes | 3 | 1 | 2 | 1 | 1 | 1 | 2 | 2 | 2 | 2 |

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

For 13 of the shapes there is no nonzero nonnegative vector in the kernel at all. The checker appends the normalization that the coordinates sum to 1 and performs rational Gaussian elimination for each of the 63 nonempty possible supports. This suffices because a feasible vector of minimum support has linearly independent augmented columns. Dependence would permit moving along the kernel until a positive coordinate vanished.

The finite search also admits an area-based derivation of its conjugacy tests. Conjugate the boundary-area equation by any primitive-root automorphism. Its right-hand side is a nonnegative factor times a real square, and the tile count is positive. The sign of the product of the polygon sine and the three transformed tile sines is therefore nonnegative. All four signs are determined by integer division. Of the 3,001 raw keys at the 21 orders, 87 pass this sign test. For each of these keys, every ordinary corner profile of at most two angles obeys the fractional-part equations. Thus the two-angle corner theorem suffices as the finite-order geometric input. [Area proof](../RegularPolygonTiling/ConjugateArea.lean) · [Finite check](../RegularPolygonTiling/AreaSignSearch.lean)

## Four remaining configurations

For each case, the checker verifies exact row-span identities for \(M\). The table records their consequences for nonnegative \(u,v,w\).

| Polygon | Tile angles in units of \(\pi\) | Consequence |
|---|---|---|
| Pentagon | \((1,9,20)/30\) | \(v^2+w^2=0\), followed by \(19u^2=0\). |
| Pentagon | \((1,6,13)/20\) | \(v^2+w^2=0\), followed by \(-19u^2=0\). |
| Pentagon | \((1,3,6)/10\) | \(uw=vw=0\) and \(-u^2+2uv+4v^2+5w^2=0\). |
| Decagon | \((1,2,7)/10\) | \(2uw+v^2+3w^2=0\), so \(v=w=0\). |

The first two rows contradict \(L>0\). In the third, \(w>0\) would force \(u=v=0\) and then \(w=0\). For \(w=0\) the equation gives \((u-v)^2=5v^2\), whose only integer solution is \(u=v=0\).

For the decagon, the relation holds for each polygon side. Thus every boundary tile edge has the shortest length, opposite the \(18^\circ\) angle. Each \(144^\circ\) polygon corner contains at most two tile angles, and the only possible sum is \(18^\circ+126^\circ\). Both tiles at this corner contribute a boundary edge. The tile meeting it at \(18^\circ\) has only the two longer sides incident to that vertex, giving a contradiction.

The Lean draft uses another argument for the final incidence. Assume every boundary edge is shortest. Each has one 126° endpoint and one 36° endpoint. Consider the finite chain of tile edges along one polygon side. The first edge cannot have its 126° endpoint at the first corner, since the adjacent polygon side brings an angle of at least 36°. Its 126° angle must therefore be at the other end. Two 126° angles exceed the available 180° at a subdivision point, so the next edge must also have its 126° end on the right. Propagation forces a 126° endpoint at the far polygon corner, where it again exceeds the available angle once the adjacent edge is included. [Lean proof](../RegularPolygonTiling/DecagonIncidence.lean)

This exhausts the finite orders and establishes the claimed classification subject to the cited theorems and the checker. Running `python regular_polygon_checker.py` reproduces the counts and checks the four final systems of equations.

## The finite gap in the 2012 theorem

The later similar-triangle theorem reduces the problem to a small list of orders under additional geometric results. An independent route enumerates every allowed order up to the original 2012 cutoff of 420. Irregular tilings supply three rational angles and two independent integer vertex equations. Sorting the angles and solving these rows generates a finite set containing the prototype of any such tiling. Conjugating the area identity requires the product of the four sine signs to be nonnegative for every unit modulo the common period. A separating linear functional on the possible vertex-count rows can exclude a surviving key because the total multiplicities of the three labels agree.

Across 415 orders the enumeration produces 7,674,019 normalized keys. The sign test retains 1,276 and the vertex balance test eliminates five. Of the remaining 1,271, two per order are the standard shapes and one per order is the excluded isosceles tip. Exact boundary and area arguments rule out the other 26, including two at order 60. The argument permits arbitrary corner multiplicities. The Python and C++ replays use integer arithmetic and agree on the orders shared by both computations. The corresponding Lean decisions and the passage from actual dissections to the candidate list are uncompiled. [Order tests](../RegularPolygonTiling/BoundedOrders.lean) · [Candidate completeness](../RegularPolygonTiling/CapFreeIncidence.lean) · [New certificates](../RegularPolygonTiling/ExtraAreaObstructions.lean)

## A single corner above 420

Let a finite irregular tiling have sorted angle numerators \(a,b,c\) over denominator \(D\), and let \(n\ge421\). Take the direction grid of modulus \(4nD\). Propagating directions through pairs of tiles sharing a segment puts every tile edge on this grid, including edges at T-junctions. A unit multiplier on the grid induces an automorphism of the real cyclotomic coordinate field. Extending it additively to real coordinates and correcting the sign of the sine coordinate maps each original polygon vertex to its star-polygon vertex. The conjugated area sign and the triangle angle sum force the image of each tile to preserve its signed orientation and have angles given by the three fractional residues. [Direction propagation](../RegularPolygonTiling/TileAdjacency.lean) · [Scalar extension](../RegularPolygonTiling/GridConjugation.lean) · [Transformed tiles](../RegularPolygonTiling/TileImages.lean)

Observe the transformed dissection from the image of vertex zero. Assign each directed segment the signed principal angle it subtends, measured in units of \(\pi\), and assign zero to a segment on a line through the observation point. On every other line the value is a difference of two arguments in a common open half-plane. It telescopes irrespective of the order of intermediate endpoints. The two banks of each original supporting line have the same signed endpoint multiplicities in the original dissection and the centre fan. Their contributions therefore agree after conjugation. Every oriented triangle contributes a nonnegative amount. A triangle at the distinguished vertex contributes precisely its angle there. The radial edges of the reference fan cancel, and the remaining polygon chain subtends \(1-2(j\bmod n)/n\) for each admissible unit multiplier \(j\). The resulting upper bound and the original rational angle congruence give equality for the sum of the corner residues. [Interval endpoint identity](../RegularPolygonTiling/BankPotentials.lean) · [Oriented line sums](../RegularPolygonTiling/LineCurrents.lean) · [Star angle](../RegularPolygonTiling/StarCorner.lean) · [Conjugate equation](../RegularPolygonTiling/FirstCornerConjugacy.lean)

The modular corner tests force at most two tile angles to meet there. Write \(\delta=1-2/n\). A single angle gives \(\delta\), two equal labels give \(\delta/2\), and two distinct labels leave \(2/n\) at the third vertex of the tile. Residue descent gives the excluded isosceles tip in the first case and the centre-fan triangle in the third. [Uniform corner bound](../RegularPolygonTiling/UniformCornerCap.lean) · [Residue descent](../RegularPolygonTiling/ResidueDescent.lean)

For the half-corner case, call the other angles \(b\le c\). Equal global counts of the three labels and irregularity supply a vertex with more \(c\)-labels than \(b\)-labels. Its angle equation and the triangle sum determine \(b,c\) as affine functions of \(1/n\). There are 420 choices of bounded multiplicities and angle sum on this row. When all three constant coefficients are positive, integral separation forces the constant and linear coefficients in every vertex equation to agree separately. The linear coefficients sum to zero over all tiles, whereas an original corner contributes a negative term and every other vertex contributes zero. The remaining possibilities for \(b\) are \(2/(3n),1/n,4/(3n),2/n,4/n\). Explicit units rule out the first, third and fifth values. The other two give the half-fan and centre-fan triangles. [Vertex separation](../RegularPolygonTiling/FrozenAngles.lean) · [Bounded coefficients](../RegularPolygonTiling/HalfCornerFamilies.lean) · [Five possibilities](../RegularPolygonTiling/HalfCornerLaw.lean)

The unconditional statement in the uncompiled source is `regular_polygon_classification`. An alternative declaration, `classification_from_2012_tail`, records how the published large-order result combines with the finite calculation. [Lean statements](../Solution.lean) · [Independent benchmark](../Challenge.lean)
