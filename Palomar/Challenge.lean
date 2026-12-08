module

public import Mathlib

@[expose] public section

/-!
# Congruent triangular tilings of regular polygons

The conjectured shapes are the sectors of the centre fan and their halves.
The sector tilings and polygon area are explicit. The finite angle search
and the sine and area equation exclude the exceptional catalogue, with a
boundary incidence hypothesis in the exceptional decagon. The full
classification also assumes the reduction of geometric tilings to angle data.
Angles are in units of π.
-/

-- BEGIN SHARED DEFINITIONS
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

/-- Coefficients in the order u², 2uv, 2uw, v², 2vw, w². -/
structure Row where
  aa : ℤ
  ab : ℤ
  ac : ℤ
  bb : ℤ
  bc : ℤ
  cc : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- The homogeneous quadratic form in the integer counts of three tile-side lengths. -/
def Row.eval (r : Row) (u v w : ℤ) : ℤ :=
  r.aa*u^2 + r.ab*(2*u*v) + r.ac*(2*u*w) +
  r.bb*v^2 + r.bc*(2*v*w) + r.cc*w^2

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
noncomputable def squaredDistance (p q : Point) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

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
noncomputable def angleAt (origin a b : Point) : ℝ :=
  Real.arccos (((a.1-origin.1)*(b.1-origin.1) + (a.2-origin.2)*(b.2-origin.2)) /
    (Real.sqrt (squaredDistance origin a) * Real.sqrt (squaredDistance origin b))) /
    Real.pi

/-- Angles at the three labelled vertices, as fractions of π. -/
noncomputable def Triangle.angles (t : Triangle) : List ℝ :=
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
noncomputable def central (n : ℕ) : List ℝ :=
  let h := 1/2 - 1/(n : ℝ)
  [h, h, 2/(n : ℝ)]

/-- Angles of one half of the central sector. -/
noncomputable def halfCentral (n : ℕ) : List ℝ :=
  [1/2 - 1/(n : ℝ), 1/(n : ℝ), 1/2]

/-- An unordered angle triple from one of the two sector constructions. -/
def Canonical (n : ℕ) (s : List ℝ) : Prop := s.Perm (central n) ∨ s.Perm (halfCentral n)

/-- The rational angle triple regarded as real angles in units of π. -/
noncomputable def Key.angles (k : Key) : List ℝ := k.rationals.map (fun q : ℚ => (q : ℝ))

/-- Published regular/irregular and large-order reductions, corner theorem,
    conjugacy condition and elementary angle counting. -/
def GeometricAngleReduction : Prop :=
  ∀ n s, AllowedOrder n → Realizes n s → ¬ Canonical n s →
    ∃ k : Key, k.sides = n ∧ n ∈ finiteOrders ∧ k.angles.Perm s ∧
      AngleConditions k ∧ ¬ TipShape k

/-- The sector cut out by the origin and the first two polygon vertices. -/
noncomputable def sectorPrototype (n : ℕ) : Triangle :=
  let θ := 2 * Real.pi / (n : ℝ)
  ⟨(0, 0), (1, 0), (Real.cos θ, Real.sin θ)⟩

/-- One half of the first sector, with its third vertex at the side midpoint. -/
noncomputable def halfSectorPrototype (n : ℕ) : Triangle :=
  let θ := 2 * Real.pi / (n : ℝ)
  ⟨(0, 0), (1, 0), ((1 + Real.cos θ) / 2, Real.sin θ / 2)⟩

/-- The exceptional decagon has angles π/10, 2π/10 and 7π/10. -/
def decagonKey : Key := ⟨10,1,2,7,10⟩

/-- Each entry gives a normalized extra angle triple and the coefficient rows
of its boundary-area calculation. The six columns multiply
`u², 2uv, 2uw, v², 2vw, w²` in that order. -/
def boundarySystems : List (Key × List Row) := [
  (⟨5, 1, 9, 20, 30⟩,
   [⟨0, 0, 13, 0, -6, 0⟩, ⟨19, -38, 0, 46, 0, 27⟩, ⟨0, 0, -43, 0, 26, 0⟩, ⟨-13, 26, 0, -37, 0, -24⟩]),
  (⟨5, 1, 6, 13, 20⟩,
   [⟨0, 29, 0, 0, -14, 0⟩, ⟨-19, 0, 19, -8, 0, 11⟩, ⟨0, -51, 0, 0, 31, 0⟩, ⟨12, 0, -12, -1, 0, -13⟩]),
  (⟨5, 1, 3, 6, 10⟩,
   [⟨0, 0, -1, 0, -1, 0⟩, ⟨-1, 1, 0, 4, 0, 5⟩, ⟨0, 0, 2, 0, 3, 0⟩]),
  (⟨9, 5, 6, 7, 18⟩,
   [⟨0, -1, 0, 0, 4, 0⟩, ⟨1, 0, 2, -15, 0, -14⟩, ⟨0, 2, 0, 0, -7, 0⟩, ⟨0, 0, 0, 1, 0, 1⟩]),
  (⟨10, 1, 2, 7, 10⟩,
   [⟨0, 1, 0, 0, -1, 0⟩, ⟨0, 0, 1, 1, 0, 3⟩, ⟨0, 0, 0, 0, 1, 0⟩]),
  (⟨10, 2, 6, 7, 15⟩,
   [⟨-4, 7, -3, -3, 1, 1⟩, ⟨0, 1, 0, 0, 1, 0⟩, ⟨1, -2, 1, 1, 0, 0⟩]),
  (⟨12, 3, 4, 5, 12⟩,
   [⟨0, 2, 0, 0, -1, 0⟩, ⟨2, 0, 4, 3, 0, 5⟩, ⟨0, 0, 0, 0, 1, 0⟩]),
  (⟨14, 3, 5, 6, 14⟩,
   [⟨0, 0, 1, 0, -1, 0⟩, ⟨5, -4, 0, -4, 0, 1⟩, ⟨0, 0, -4, 0, 1, 0⟩, ⟨-1, 1, 0, 1, 0, 0⟩]),
  (⟨18, 2, 3, 4, 9⟩,
   [⟨1, 3, 2, 3, 3, 4⟩, ⟨1, 0, 2, 0, 3, 1⟩]),
  (⟨20, 3, 8, 9, 20⟩,
   [⟨0, 1, 0, 0, 0, 0⟩, ⟨-7, 0, 18, 30, 0, 23⟩, ⟨0, -4, 0, 0, -3, 0⟩, ⟨6, 0, -19, -25, 0, -19⟩, ⟨-1, 0, 4, 5, 0, 4⟩]),
  (⟨20, 4, 7, 9, 20⟩,
   [⟨0, 2, -1, 0, 0, 0⟩, ⟨-20, 0, 0, 11, 4, -9⟩, ⟨0, -4, 5, 0, 0, 0⟩, ⟨25, 0, 0, -13, -7, 12⟩, ⟨-5, 0, 0, 3, 2, -2⟩]),
  (⟨24, 5, 8, 11, 24⟩,
   [⟨0, -1, 0, 0, 0, 0⟩, ⟨2, 0, 4, -7, 0, -5⟩, ⟨0, 1, 0, 0, 5, 0⟩, ⟨-5, 0, -10, 18, 0, 13⟩]),
  (⟨24, 6, 7, 11, 24⟩,
   [⟨0, -2, -1, 0, 0, 0⟩, ⟨18, 0, 0, -2, 3, 16⟩, ⟨0, 1, 9, 0, 0, 0⟩, ⟨-12, 0, 0, 1, -4, -11⟩, ⟨2, 0, 0, 0, 1, 2⟩]),
  (⟨30, 5, 11, 14, 30⟩,
   [⟨0, 0, -1, 0, 1, 0⟩, ⟨9, -3, 0, -2, 0, 7⟩, ⟨0, 0, 3, 0, -1, 0⟩, ⟨-6, 1, 0, 1, 0, -5⟩, ⟨1, 0, 0, 0, 0, 1⟩]),
  (⟨30, 3, 5, 7, 15⟩,
   [⟨10, 15, 20, 3, -3, 13⟩, ⟨5, 15, 10, 12, 18, 17⟩, ⟨0, 0, 0, 2, 3, 2⟩]),
  (⟨42, 2, 9, 10, 21⟩,
   [⟨1, -7, 6, 7, -21, 8⟩, ⟨10, 7, -3, -42, 0, -32⟩, ⟨4, 7, -4, -21, 21, -17⟩, ⟨-2, 0, 2, 14, 7, 12⟩]),
  (⟨42, 5, 6, 10, 21⟩,
   [⟨10, -14, -11, -14, 21, -4⟩, ⟨-13, 7, -6, 7, -21, -6⟩, ⟨-8, 7, -1, 7, -28, -1⟩, ⟨4, 0, 4, 0, 7, 4⟩])
]

/-- The exceptional angle keys in the order of the boundary systems. -/
def exceptionalKeys : List Key := boundarySystems.map Prod.fst

namespace Area

/-- The area and boundary-length equation for one polygon side. The three
triangle angles are the normalized entries of the key multiplied by π. -/
def TrigonometricIdentity (k : Key) (u v w : ℤ) : Prop :=
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun a : ℕ => Real.sin (Real.pi * (a : ℝ) / (k.denominator : ℝ))
  ∃ m : ℕ, 2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c =
    (k.sides : ℝ) * (1 + Real.cos x) * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c)^2

/-- Boundary and area formulas in a unit-circumradius polygon. The triangle
side lengths are a positive common scale times the sines of its three angles.
The first equality is the squared chord length; the second equates twice the
polygon area to twice the combined area of the congruent triangles. -/
def SideAndAreaData (k : Key) (u v w : ℤ) : Prop :=
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun a : ℕ => Real.sin (Real.pi * (a : ℝ) / (k.denominator : ℝ))
  ∃ (m : ℕ) (scale : ℝ), 0 < m ∧ 0 < scale ∧
    (scale * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c))^2 = 2*(1 - Real.cos x) ∧
    (m : ℝ)*scale^2*s k.a*s k.b*s k.c = (k.sides : ℝ)*Real.sin x

end Area

/-- Signed determinant of the two edge vectors based at the first vertex. -/
noncomputable def Triangle.cross (t : Triangle) : ℝ :=
  (t.q.1 - t.p.1) * (t.r.2 - t.p.2) - (t.q.2 - t.p.2) * (t.r.1 - t.p.1)

/-- Euclidean length in the Cartesian coordinates of the tiling model. -/
noncomputable def sideLength (p q : Point) : ℝ := Real.sqrt (squaredDistance p q)

/-- The common side-length multiplier in the sine rule, equal to the three
side lengths multiplied together and divided by twice the unsigned area. -/
noncomputable def Triangle.sineScale (t : Triangle) : ℝ :=
  sideLength t.q t.r * sideLength t.r t.p * sideLength t.p t.q / |t.cross|

/-- In any putative tiling of the regular decagon by the (18°,36°,126°)
triangle, at least one actual tile has a segment on an actual polygon side
whose length exceeds the short side of the prototype. -/
def DecagonMarkedSide : Prop :=
  let v := fun j : ℕ =>
    let a := (j:ℝ)*(2*(Real.pi/((10:ℕ):ℝ)))
    (Real.cos a,Real.sin a)
  ∀ (t : Triangle), t.nondegenerate → t.angles.Perm decagonKey.angles →
    ∀ (m : ℕ) (pieces : Fin m → Triangle),
      (∀ i, (pieces i).congruent t) →
      (∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)) →
      (⋃ i, (pieces i).region) = polygon 10 →
      ∃ (i : Fin 10) (j : Fin m) (x y : Point),
        (pieces j).region ∩ segment ℝ (v i.val) (v (i.val+1)) =
          segment ℝ x y ∧ t.sineScale * Real.sin (Real.pi/10) < sideLength x y

end RegularPolygonTiling
-- END SHARED DEFINITIONS

namespace RegularPolygonTiling

/-- At the orders in `finiteOrders`, the angle and vertex-count
conditions force a standard shape, the isosceles tip, or a listed triple. -/
theorem angleAlternatives (k : Key) (hn : k.sides ∈ finiteOrders) (h : AngleConditions k) :
    CanonicalQ k ∨ TipShape k ∨ k ∈ exceptionalKeys := by
  sorry

/-- The cardinality and distinctness of the normalized catalogue keys. -/
theorem catalogueSize : exceptionalKeys.Nodup ∧ exceptionalKeys.length = 17 := by
  sorry

/-- The listed quadratic systems exclude a positive-length
boundary with nonnegative integer counts, including the decagon side condition. -/
theorem noBoundaryCounts (k : Key) (rows : List Row) (hk : (k, rows) ∈ boundarySystems)
    (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hnz : 0 < u+v+w)
    (hdec : k = decagonKey → 0 < v+w) :
    ¬ (∀ r ∈ rows, r.eval u v w = 0) := by
  sorry

/-- The exceptional angle triples cannot satisfy the real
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

/-- The catalogue entries other than the exceptional decagon cannot tile their polygons. -/
theorem exceptional_impossible_except_decagon (k : Key) (hk : k ∈ exceptionalKeys)
    (hne : k ≠ decagonKey) : ¬ Realizes k.sides k.angles := by
  sorry

/-- Under the angle reduction, the exceptional decagon is the only noncanonical possibility. -/
theorem classification_up_to_decagon (angleReduction : GeometricAngleReduction)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) (ht : Realizes n s) :
    Canonical n s ∨ (n = 10 ∧ decagonKey.angles.Perm s) := by
  sorry

/-- The Euclidean classification for unrestricted congruent tilings, given the
geometric angle reduction and the special decagon boundary incidence. -/
theorem conditionalClassification (angleReduction : GeometricAngleReduction)
    (decagon : DecagonMarkedSide)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  sorry

end RegularPolygonTiling
