module

public import Mathlib

@[expose] public section

/-!
# Rational angle candidates for triangular tilings of regular polygons

All seventeen exceptional triangles and the isosceles tip are excluded. The
classification still assumes the global geometric angle reduction.
-/

noncomputable section
namespace RegularPolygonTiling

/-- Angles are sorted, given in units of π. -/
structure Key where
  sides : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  denominator : ℕ
  deriving DecidableEq, Repr, Inhabited
/-- Three angles in units of π, encoded with their common positive denominator. -/
def Key.rationals (k : Key) : List ℚ :=
  [(k.a : ℚ)/k.denominator, (k.b : ℚ)/k.denominator, (k.c : ℚ)/k.denominator]
/-- Sort a positive rational angle triple and clear its least common denominator. -/
def pack (n : ℕ) (a b c : ℚ) : Key :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  let mid := a+b+c-lo-hi
  let d := Nat.lcm lo.den (Nat.lcm mid.den hi.den)
  let num := fun (z : ℚ) => z.num.natAbs * (d / z.den)
  ⟨n, num lo, num mid, num hi, d⟩
/-- The smallest encoded angle in units of π. -/
def Key.qa (k : Key) : ℚ := (k.a : ℚ)/k.denominator
/-- The middle encoded angle in units of π. -/
def Key.qb (k : Key) : ℚ := (k.b : ℚ)/k.denominator
/-- The largest encoded angle in units of π. -/
def Key.qc (k : Key) : ℚ := (k.c : ℚ)/k.denominator
/-- Orders left by the large-order reduction: 5, 7 through 24, 30 and 42. -/
def finiteOrders : List ℕ := [5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,30,42]

/-- Multiplicities of the three labelled tile angles at one vertex. -/
structure Counts where
  p : ℕ
  q : ℕ
  r : ℕ

/-- Sum of the angles represented by a vertex profile, in units of π. -/
def Counts.weight (v : Counts) (k : Key) : ℚ :=
  ((v.p*k.a + v.q*k.b + v.r*k.c : ℕ) : ℚ) / k.denominator
/-- Interior angle of the regular polygon in units of π. -/
def cornerAngle (n : ℕ) : ℚ := 1 - 2/(n : ℚ)
/-- The integer form of the fractional-part conditions (K). The modulus
    d is a common multiple of the angular denominator and the polygon order. -/
def GaloisCorner (k : Key) (v : Counts) : Prop :=
  let n := k.sides
  let d := Nat.lcm n k.denominator
  ∀ j : Fin d, Nat.Coprime j.val d → 2*(j.val % n) < n →
    let a := (j.val*k.a*(d/k.denominator)) % d
    let b := (j.val*k.b*(d/k.denominator)) % d
    let c := (j.val*k.c*(d/k.denominator)) % d
    a+b+c = d ∧ n*(v.p*a + v.q*b + v.r*c) = d*(n-2*(j.val % n))

/-- Positive sorted normalized angles with a globally balanced set of integer vertex profiles. Each pair of angle labels has unequal counts somewhere, as required for an irregular tiling. -/
def AngleConditions (k : Key) : Prop :=
  0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧
  k.a+k.b+k.c = k.denominator ∧
  pack k.sides k.qa k.qb k.qc = k ∧
  ∃ (corners others : List Counts),
    corners.length = k.sides ∧
    (∀ v ∈ corners, 1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧
      v.weight k = cornerAngle k.sides ∧ GaloisCorner k v) ∧
    (∀ v ∈ others, v.weight k = 1 ∨ v.weight k = 2) ∧
    let all := corners ++ others
    ((all.map Counts.p).sum = (all.map Counts.q).sum ∧
     (all.map Counts.q).sum = (all.map Counts.r).sum) ∧
    (∃ v ∈ all, v.p ≠ v.q) ∧ (∃ v ∈ all, v.q ≠ v.r) ∧ (∃ v ∈ all, v.r ≠ v.p)

/-- The isosceles tip shape with base angles π/n, up to relabelling. -/
def TipShape (k : Key) : Prop :=
  let n : ℚ := k.sides
  k.rationals.Perm [1/n, 1/n, 1-2/n]

/-- The central sector or its half, written as unordered rational angle triples. -/
def CanonicalQ (k : Key) : Prop :=
  let n : ℚ := k.sides
  let h := 1/2-1/n
  k.rationals.Perm [h,h,2/n] ∨ k.rationals.Perm [h,1/n,1/2]

/-- The real coordinate plane. -/
abbrev Point := ℝ × ℝ

/-- Squared Euclidean distance in Cartesian coordinates. -/
def squaredDistance (p q : Point) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

/-- Three labelled vertices in the plane. -/
structure Triangle where
  p : Point
  q : Point
  r : Point

/-- Nonzero signed area, expressed by the determinant of two sides. -/
def Triangle.nondegenerate (t : Triangle) : Prop :=
  (t.q.1-t.p.1)*(t.r.2-t.p.2) ≠ (t.q.2-t.p.2)*(t.r.1-t.p.1)

/-- Closed convex hull of the vertices. -/
def Triangle.region (t : Triangle) : Set Point := convexHull ℝ {t.p, t.q, t.r}

/-- Labelled SSS congruence allows both orientations. Vertices may be
    relabelled when choosing each triangle in a tiling. -/
def Triangle.congruent (s t : Triangle) : Prop :=
  squaredDistance s.q s.r = squaredDistance t.q t.r ∧
  squaredDistance s.r s.p = squaredDistance t.r t.p ∧
  squaredDistance s.p s.q = squaredDistance t.p t.q

/-- The interior angle divided by π, via the Euclidean cosine formula. -/
def angleAt (origin a b : Point) : ℝ :=
  Real.arccos (((a.1-origin.1)*(b.1-origin.1) + (a.2-origin.2)*(b.2-origin.2)) /
    (Real.sqrt (squaredDistance origin a) * Real.sqrt (squaredDistance origin b))) /
    Real.pi

/-- Angles at the three labelled vertices, as fractions of π. -/
def Triangle.angles (t : Triangle) : List ℝ :=
  [angleAt t.p t.q t.r, angleAt t.q t.r t.p, angleAt t.r t.p t.q]

/-- The convex hull of the n equally spaced points on the unit circle. -/
def polygon (n : ℕ) : Set Point := convexHull ℝ (Set.range (fun i : Fin n =>
  let arg := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  (Real.cos arg, Real.sin arg)))

/-- A congruent dissection of the regular n-gon using exactly m labelled triangles. -/
def TilesWithCount (n m : ℕ) (prototype : Triangle) : Prop :=
  ∃ pieces : Fin m → Triangle, (∀ i, (pieces i).congruent prototype) ∧
    (∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)) ∧
    (⋃ i, (pieces i).region) = polygon n

/-- A finite nonempty cover by congruent closed triangles with disjoint interiors. -/
def Tiles (n : ℕ) (prototype : Triangle) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (pieces : Fin m → Triangle),
    (∀ i, (pieces i).congruent prototype) ∧
    (∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)) ∧
    (⋃ i, (pieces i).region) = polygon n

/-- Existence of a nondegenerate prototype with these angles that tiles the polygon. -/
def Realizes (n : ℕ) (angles : List ℝ) : Prop :=
  ∃ t : Triangle, t.nondegenerate ∧ t.angles.Perm angles ∧ Tiles n t

/-- Polygon orders in the conjecture, excluding 3, 4 and 6. -/
def AllowedOrder (n : ℕ) : Prop := 3 ≤ n ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6

/-- Angles of a sector cut out by the center and the endpoints of a side. -/
def central (n : ℕ) : List ℝ :=
  let h := 1/2 - 1/(n : ℝ)
  [h, h, 2/(n : ℝ)]

/-- Angles of one half of the central sector. -/
def halfCentral (n : ℕ) : List ℝ :=
  [1/2 - 1/(n : ℝ), 1/(n : ℝ), 1/2]

/-- An unordered angle triple from one of the two sector constructions. -/
def Canonical (n : ℕ) (s : List ℝ) : Prop := s.Perm (central n) ∨ s.Perm (halfCentral n)

/-- The rational angle triple regarded as real angles in units of π. -/
def Key.angles (k : Key) : List ℝ := k.rationals.map (fun q : ℚ => (q : ℝ))

/-- The isosceles triangle whose largest angle equals a polygon corner. -/
def tipAngles (n : ℕ) : List ℝ := [1/(n : ℝ), 1/(n : ℝ), 1-2/(n : ℝ)]
/-- The triangle with two angles π/n cannot tile any allowed regular polygon. -/
theorem tipShapeImpossible (n : ℕ) (hn : AllowedOrder n) :
    ¬ Realizes n (tipAngles n) := by
  sorry

/-- Published regular/irregular and large-order reductions, corner theorem,
    conjugacy condition and elementary angle counting. -/
def GeometricAngleReduction : Prop :=
  ∀ n s, AllowedOrder n → Realizes n s → ¬ Canonical n s →
    s.Perm (tipAngles n) ∨
      ∃ k : Key, k.sides = n ∧ n ∈ finiteOrders ∧ k.angles.Perm s ∧ AngleConditions k

namespace Fan

def ray (a : ℝ) : Point := (Real.cos a, Real.sin a)
def halfStep (n : ℕ) := Real.pi / (n : ℝ)
def start (n i : ℕ) := (i : ℝ) * (2 * halfStep n)
def vertex (n i : ℕ) := ray (start n i)

end Fan

/-- Actual positions of the polygon corners in the Cartesian model. -/
def polygonCorners (n : ℕ) : Finset Point := by
  classical
  exact Finset.univ.image (fun i : Fin n => Fan.vertex n i.val)


/-- Counts of tile vertices with each of the three labels at a given point.
Each triangle is labelled as in the SSS congruence in the tiling definition. -/
def vertexCounts {m : ℕ} (t : Fin m → Triangle) (x : Point) : Counts := by
  classical
  exact ⟨(Finset.univ.filter (fun i => (t i).p = x)).card,
    (Finset.univ.filter (fun i => (t i).q = x)).card,
    (Finset.univ.filter (fun i => (t i).r = x)).card⟩

/-- Polygon corners together with all tile vertices, including T-junctions. -/
def tilingVertices {m : ℕ} (n : ℕ) (t : Fin m → Triangle) : Finset Point := by
  classical
  exact polygonCorners n ∪ (Finset.univ.image (fun i => (t i).p) ∪
    Finset.univ.image (fun i => (t i).q) ∪ Finset.univ.image (fun i => (t i).r))

/-- A Euclidean dissection with triangle vertices labelled in the increasing
order of their angle key. -/
structure LabelledDissection (k : Key) where
  prototype : Triangle
  nd : prototype.nondegenerate
  angles : prototype.angles = k.angles
  count : ℕ
  positive : 0 < count
  pieces : Fin count → Triangle
  congruent : ∀ i, (pieces i).congruent prototype
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)
  covers : (⋃ i, (pieces i).region) = polygon k.sides

def LabelledDissection.irregular {k : Key} (d : LabelledDissection k) : Prop :=
  let vs := tilingVertices k.sides d.pieces
  let f := vertexCounts d.pieces
  (∃ x ∈ vs, (f x).p ≠ (f x).q) ∧ (∃ x ∈ vs, (f x).q ≠ (f x).r) ∧
    (∃ x ∈ vs, (f x).r ≠ (f x).p)

/-- A Euclidean dissection before any assertion about the rationality of its angles. -/
structure RealDissection (n : ℕ) where
  prototype : Triangle
  nd : prototype.nondegenerate
  count : ℕ
  positive : 0 < count
  pieces : Fin count → Triangle
  congruent : ∀ i, (pieces i).congruent prototype
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)
  covers : (⋃ i, (pieces i).region) = polygon n

def Triangle.A (t : Triangle) := angleAt t.p t.q t.r
def Triangle.B (t : Triangle) := angleAt t.q t.r t.p
def Triangle.C (t : Triangle) := angleAt t.r t.p t.q

def Counts.realWeight (v : Counts) (s : Triangle) : ℝ := v.p*s.A+v.q*s.B+v.r*s.C

def RealDissection.irregular {n : ℕ} (d : RealDissection n) : Prop :=
  let vs := tilingVertices n d.pieces
  let f := vertexCounts d.pieces
  (∃ x ∈ vs, (f x).p ≠ (f x).q) ∧ (∃ x ∈ vs, (f x).q ≠ (f x).r) ∧
    (∃ x ∈ vs, (f x).r ≠ (f x).p)

def Counts.rankDet (u v : Counts) : ℚ :=
  ((u.p:ℚ)-u.r)*((v.q:ℚ)-v.r) - ((u.q:ℚ)-u.r)*((v.p:ℚ)-v.r)

def RealDissection.independentRows {n : ℕ} (d : RealDissection n) : Prop :=
  ∃ x ∈ tilingVertices n d.pieces, ∃ y ∈ tilingVertices n d.pieces,
    (vertexCounts d.pieces x).rankDet (vertexCounts d.pieces y) ≠ 0

/-- Regular congruent tilings of the allowed polygons have canonical shape. -/
def RegularTilingAngleLaw : Prop :=
  ∀ n, AllowedOrder n → ∀ d : RealDissection n, ¬ d.irregular → Canonical n d.prototype.angles

/-- For an irregular tiling two actual incidence rows are independent modulo
the angle-sum row (1,1,1). This is the determinant input used in the proof
of Laczkovich 2012, Lemma 3.2. -/
def IrregularIncidenceRankLaw : Prop :=
  ∀ n, AllowedOrder n → ∀ d : RealDissection n, d.irregular → d.independentRows

/-- The regular-tiling classification and rationality for irregular congruent
tilings (Laczkovich 2012, Theorem 3.4(ii) and Lemma 3.2), with labels sorted. -/
def IrregularRationalReduction : Prop :=
  ∀ n s, AllowedOrder n → Realizes n s → ¬ Canonical n s →
    ∃ (k : Key) (d : LabelledDissection k), k.sides = n ∧ k.angles.Perm s ∧
      (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator ∧
        pack k.sides k.qa k.qb k.qc = k) ∧ d.irregular

/-- Large orders in the rational classification, including the isosceles tip
as an allowed output (Laczkovich 2021, Theorem 1.1). -/
def LargeOrderAngleLaw : Prop :=
  ∀ (k : Key), 25 ≤ k.sides → k.sides ≠ 30 → k.sides ≠ 42 →
    LabelledDissection k → Canonical k.sides k.angles ∨ k.angles.Perm (tipAngles k.sides)

/-- The corner-count bound and fractional-part equations at the original
vertices, in Laczkovich 2021, Theorem 1.2 and Lemma 1.10. -/
def CornerConjugacyLaw : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    0 < k.a → k.a+k.b+k.c = k.denominator →
    ∀ x ∈ polygonCorners k.sides, let v := vertexCounts d.pieces x
      v.p+v.q+v.r ≤ 2 ∧ GaloisCorner k v

/-- The geometric vertex equations at original corners, straight-through
T-junctions, and ordinary interior vertices. Multiplicities are the actual
counts in the given labelled dissection. -/
theorem labelled_vertex_weights (k : Key) (d : LabelledDissection k) (hn : 3≤k.sides) :
    (∀ x ∈ polygonCorners k.sides, 1 ≤ (vertexCounts d.pieces x).p+
        (vertexCounts d.pieces x).q+(vertexCounts d.pieces x).r ∧
        (vertexCounts d.pieces x).weight k=cornerAngle k.sides) ∧
    ∀ x ∈ tilingVertices k.sides d.pieces, x ∉ polygonCorners k.sides →
      (vertexCounts d.pieces x).weight k=1 ∨ (vertexCounts d.pieces x).weight k=2 := by

  sorry

/-- The sector cut out by the origin and the first two polygon vertices. -/
def sectorPrototype (n : ℕ) : Triangle :=
  let θ := 2 * Real.pi / (n : ℝ)
  ⟨(0, 0), (1, 0), (Real.cos θ, Real.sin θ)⟩

/-- One half of the first sector, with its third vertex at the side midpoint. -/
def halfSectorPrototype (n : ℕ) : Triangle :=
  let θ := 2 * Real.pi / (n : ℝ)
  ⟨(0, 0), (1, 0), ((1 + Real.cos θ) / 2, Real.sin θ / 2)⟩

/-- The exceptional decagon has angles π/10, 2π/10 and 7π/10. -/
def decagonKey : Key := ⟨10,1,2,7,10⟩
/-- Normalized angle keys retained by the vertex-count and conjugacy tests. -/
def exceptionalKeys : List Key := [
  ⟨5, 1, 9, 20, 30⟩, ⟨5, 1, 6, 13, 20⟩, ⟨5, 1, 3, 6, 10⟩,
  ⟨9, 5, 6, 7, 18⟩, ⟨10, 1, 2, 7, 10⟩, ⟨10, 2, 6, 7, 15⟩,
  ⟨12, 3, 4, 5, 12⟩, ⟨14, 3, 5, 6, 14⟩, ⟨18, 2, 3, 4, 9⟩,
  ⟨20, 3, 8, 9, 20⟩, ⟨20, 4, 7, 9, 20⟩, ⟨24, 5, 8, 11, 24⟩,
  ⟨24, 6, 7, 11, 24⟩, ⟨30, 5, 11, 14, 30⟩, ⟨30, 3, 5, 7, 15⟩,
  ⟨42, 2, 9, 10, 21⟩, ⟨42, 5, 6, 10, 21⟩
]

namespace Area
/-- The area and boundary-length equation for one polygon side. The three
triangle angles are the normalized entries of the key multiplied by π. -/
def TrigonometricIdentity (k : Key) (u v w : ℤ) : Prop :=
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun a : ℕ => Real.sin (Real.pi * (a : ℝ) / (k.denominator : ℝ))
  ∃ m : ℕ, 2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c =
    (k.sides : ℝ) * (1 + Real.cos x) * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c)^2

end Area
/-- Signed determinant of the two edge vectors based at the first vertex. -/
def Triangle.cross (t : Triangle) : ℝ :=
  (t.q.1 - t.p.1) * (t.r.2 - t.p.2) - (t.q.2 - t.p.2) * (t.r.1 - t.p.1)
/-- Euclidean length in the Cartesian coordinates of the tiling model. -/
def sideLength (p q : Point) : ℝ := Real.sqrt (squaredDistance p q)
/-- The common side-length multiplier in the sine rule, equal to the three
side lengths multiplied together and divided by twice the unsigned area. -/
def Triangle.sineScale (t : Triangle) : ℝ :=
  sideLength t.q t.r * sideLength t.r t.p * sideLength t.p t.q / |t.cross|

/-- Pairwise commensurability of the sides. The middle side is nonzero in
every application. -/
def Triangle.commensurableSides (t : Triangle) : Prop :=
  ∃ a b : ℚ, sideLength t.q t.r = (a:ℝ)*sideLength t.r t.p ∧
    sideLength t.p t.q = (b:ℝ)*sideLength t.r t.p

/-- The metric alternative in the regular-tiling structure theorem for a
regular polygon, with the labels chosen to have equal first and second
multiplicities. The three sides are commensurable or the paired sides agree. -/
def RegularMetricLaw : Prop :=
  ∀ n, AllowedOrder n → ∀ d : RealDissection n,
    (∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) →
    sideLength d.prototype.q d.prototype.r=sideLength d.prototype.r d.prototype.p ∨
      d.prototype.commensurableSides

/-- Over all 21 exceptional polygon orders, the angle and vertex-count
conditions force a standard shape, the isosceles tip, or a listed triple. -/
theorem angleAlternatives (k : Key) (hn : k.sides ∈ finiteOrders) (h : AngleConditions k) :
    CanonicalQ k ∨ TipShape k ∨ k ∈ exceptionalKeys := by
  sorry

/-- The displayed catalogue has seventeen distinct normalized keys. -/
theorem catalogueSize : exceptionalKeys.Nodup ∧ exceptionalKeys.length = 17 := by
  sorry

/-- None of the seventeen exceptional angle triples can satisfy the real
boundary-length and tile-area equation with nonnegative integer counts of
positive total, subject to the stated longer-side condition at the decagon. -/
theorem noTrigonometricCounts (k : Key) (hk : k ∈ exceptionalKeys)
    (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hnz : 0 < u+v+w)
    (hdec : k = decagonKey → 0 < v+w) : ¬ Area.TrigonometricIdentity k u v w := by
  sorry

/-- The two proposed similarity classes are distinct at every allowed order. -/
theorem sectorShapesDistinct (n : ℕ) (hn : AllowedOrder n) :
    ¬ (central n).Perm (halfCentral n) := by
  sorry

/-- The centre fan and its midpoint subdivision use exactly n and 2n tiles. -/
theorem sectorTileCounts (n : ℕ) (hn : 3 ≤ n) :
    TilesWithCount n n (sectorPrototype n) ∧ TilesWithCount n (2*n) (halfSectorPrototype n) := by
  sorry

/-- Every canonical angle triple is realized by a congruent-triangle tiling
of the regular n-gon. The construction applies also for n = 3, 4, 6. -/
theorem canonicalRealizes (n : ℕ) (hn : 3 ≤ n) (s : List ℝ)
    (hs : Canonical n s) : Realizes n s := by
  sorry

/-- Lebesgue area of the actual convex hull of the unit-circle vertices. -/
theorem polygon_area (n : ℕ) (hn : 3 ≤ n) :
    MeasureTheory.volume (polygon n) = ENNReal.ofReal ((n:ℝ)*Real.sin (2*Real.pi/(n:ℝ))/2) := by
  sorry

/-- Each of the sixteen listed angle triples other than the distinguished
decagon triple is impossible in an actual Euclidean dissection. -/
theorem exceptional_impossible_except_decagon (k : Key) (hk : k ∈ exceptionalKeys)
    (hne : k ≠ decagonKey) : ¬ Realizes k.sides k.angles := by
  sorry

/-- Before applying the local boundary obstruction, the only remaining
noncanonical possibility is the explicitly identified decagon angle triple. -/
theorem classification_up_to_decagon (angleReduction : GeometricAngleReduction)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) (ht : Realizes n s) :
    Canonical n s ∨ (n = 10 ∧ decagonKey.angles.Perm s) := by
  sorry

/-- All seventeen angles in the catalogue are impossible in Euclidean dissections. -/
theorem exceptional_impossible (k : Key) (hk : k ∈ exceptionalKeys) :
    ¬ Realizes k.sides k.angles := by
  sorry

/-- The classification assuming the global geometric angle reduction. -/
theorem conditionalClassification (angleReduction : GeometricAngleReduction)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

/-- Classification under the published regular/irregular reduction, large-order
classification and polygon-corner conjugacy and multiplicity conditions. -/
theorem classification_of_published_angle_laws (rational : IrregularRationalReduction)
    (large : LargeOrderAngleLaw) (corners : CornerConjugacyLaw) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

/-- Two actual tiling vertices have independent multiplicity rows, modulo the
sum of the three angles. -/
theorem irregular_incidence_rank : IrregularIncidenceRankLaw := by
  sorry

/-- The three normalized angles of any irregular congruent tiling are rational.
The independent rows are obtained from the corner equations and global counts. -/
theorem irregular_angles_rational {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (irregular : d.irregular) :
    ∃ a b c : ℚ, (a:ℝ)=d.prototype.A ∧ (b:ℝ)=d.prototype.B ∧ (c:ℝ)=d.prototype.C := by
  sorry

/-- The classification given the regular-tiling theorem, the large-order
theorem, and the polygon-corner conjugacy and multiplicity conditions. -/
theorem classification_of_geometric_laws (regular : RegularTilingAngleLaw)
    (large : LargeOrderAngleLaw) (corners : CornerConjugacyLaw) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

namespace Area

def order (k : Key) : ℕ := Nat.lcm k.sides (2 * k.denominator)

end Area

/-- The corner multiplicity input for congruent triangles. The finite-order
argument recovers all needed conjugacy equations from the area itself. -/
def FiniteCornerCap : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) →
    ∀ x ∈ polygonCorners k.sides, let v := vertexCounts d.pieces x
      v.p+v.q+v.r ≤ 2

/-- Fractional-part equations at the corners, restricted to the 21 orders.
The arithmetic descent in CornerCap derives the two-angle bound from them. -/
def FiniteCornerFractions : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) →
    ∀ x ∈ polygonCorners k.sides, GaloisCorner k (vertexCounts d.pieces x)

/-- For a congruent dissection with rational angles, every primitive conjugate
of the polygon sine times the three tile sines is nonnegative. -/
theorem area_conjugate_sign (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a + k.b + k.c = k.denominator)
    (j : ℕ) (hj : Nat.Coprime j (Area.order k)) :
    0 ≤ Real.sin (2*Real.pi*(j : ℝ)/k.sides) *
      Real.sin (Real.pi*(j : ℝ)*k.a/k.denominator) *
      Real.sin (Real.pi*(j : ℝ)*k.b/k.denominator) *
      Real.sin (Real.pi*(j : ℝ)*k.c/k.denominator) := by
  sorry

/-- The fractional-part equations imply the two-angle cap at the finite orders. -/
theorem corner_cap_of_galois (k : Key) (v : Counts) (order : k.sides ∈ finiteOrders)
    (ha : 0<k.a) (hb : 0<k.b) (hc : 0<k.c)
    (total : k.a+k.b+k.c=k.denominator) (gal : GaloisCorner k v) : v.p+v.q+v.r≤2 := by
  sorry

/-- The finite-order step only needs the geometric bound of two tile angles
per corner. The sign at each primitive conjugate follows from the area
of the congruent tiles and yields the needed arithmetic tests. -/
theorem classification_of_corner_cap (regular : RegularTilingAngleLaw)
    (large : LargeOrderAngleLaw) (cap : FiniteCornerCap) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

/-- Alternatively the published corner fractional-part equations suffice.
A prime descent and the 21 finite order checks give the corner cap. -/
theorem classification_of_corner_fractions (regular : RegularTilingAngleLaw)
    (large : LargeOrderAngleLaw) (corners : FiniteCornerFractions) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

/-- At allowed orders, equality of the first two label counts at every vertex
forces the third angle to be the normalized polygon angle or its supplement. -/
theorem unpaired_vertex_angle {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) :
    d.prototype.C=2/(n:ℝ) ∨ d.prototype.C=1-2/(n:ℝ) := by
  sorry

/-- A regular-labelled tiling at an allowed order always has two
incommensurable sides. -/
theorem regular_sides_incommensurable {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) :
    ¬ d.prototype.commensurableSides := by
  sorry

/-- The geometric classification of regular tilings requires only the metric
alternative for the two labels of equal multiplicity. -/
theorem regular_classification_of_metric (metric : RegularMetricLaw) : RegularTilingAngleLaw := by
  sorry

/-- The classification of arbitrary geometric tilings given the regular
metric alternative, the large-order theorem, and the finite corner cap. -/
theorem classification_of_metric_and_corner_cap (metric : RegularMetricLaw)
    (large : LargeOrderAngleLaw) (cap : FiniteCornerCap) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

end RegularPolygonTiling
