module

public import RegularPolygonTiling.FirstCornerConjugacy
public import RegularPolygonTiling.BoundedOrders
public import RegularPolygonTiling.HalfCornerTemplates
public import RegularPolygonTiling.OneCornerLaw
public import RegularPolygonTiling.ExtraAreaObstructions
public import RegularPolygonTiling.PolygonSideFans
public import RegularPolygonTiling.UniformCornerCap
public import RegularPolygonTiling.ThirdsHalf
public import RegularPolygonTiling.RegularMetric
public import RegularPolygonTiling.TrigonometricArea
public import RegularPolygonTiling.PolygonArea
public import RegularPolygonTiling.DecagonIncidence

@[expose] public section

namespace RegularPolygonTiling

/-- The corner-count bound and fractional-part equations at the original
vertices, in Laczkovich 2021, Theorem 1.2 and Lemma 1.10. -/
def CornerConjugacyLaw : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    0 < k.a → k.a+k.b+k.c = k.denominator →
    ∀ x ∈ polygonCorners k.sides, let v := vertexCounts d.pieces x
      v.p+v.q+v.r ≤ 2 ∧ GaloisCorner k v

/-- Fractional-part equations at the corners, restricted to the 21 orders.
The arithmetic descent in CornerCap derives the two-angle bound from them. -/
def FiniteCornerFractions : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) →
    ∀ x ∈ polygonCorners k.sides, GaloisCorner k (vertexCounts d.pieces x)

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

/-- Normalized angle keys retained by the vertex-count and conjugacy tests. -/
def exceptionalKeys : List Key := [
  ⟨5, 1, 9, 20, 30⟩, ⟨5, 1, 6, 13, 20⟩, ⟨5, 1, 3, 6, 10⟩,
  ⟨9, 5, 6, 7, 18⟩, ⟨10, 1, 2, 7, 10⟩, ⟨10, 2, 6, 7, 15⟩,
  ⟨12, 3, 4, 5, 12⟩, ⟨14, 3, 5, 6, 14⟩, ⟨18, 2, 3, 4, 9⟩,
  ⟨20, 3, 8, 9, 20⟩, ⟨20, 4, 7, 9, 20⟩, ⟨24, 5, 8, 11, 24⟩,
  ⟨24, 6, 7, 11, 24⟩, ⟨30, 5, 11, 14, 30⟩, ⟨30, 3, 5, 7, 15⟩,
  ⟨42, 2, 9, 10, 21⟩, ⟨42, 5, 6, 10, 21⟩
]

/-- Check the correspondence of the advertised rows with the rows audited by
the integral linear-combination certificates. -/
theorem systems_from_records :
    boundarySystems = records.map (fun r => (r.key, r.rows)) := by decide

theorem keys_from_records : exceptionalKeys = records.map Record.key := by
  decide

end RegularPolygonTiling
