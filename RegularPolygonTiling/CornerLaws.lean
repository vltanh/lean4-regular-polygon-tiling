module

public import RegularPolygonTiling.PublishedReduction

@[expose] public section

namespace RegularPolygonTiling

/-- The corner-count bound and fractional-part equations at the original
vertices, in Laczkovich 2021, Theorem 1.2 and Lemma 1.10. -/
def CornerConjugacyLaw : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    0 < k.a → k.a+k.b+k.c = k.denominator →
    ∀ x ∈ polygonCorners k.sides, let v := vertexCounts d.pieces x
      v.p+v.q+v.r ≤ 2 ∧ GaloisCorner k v

/-- Fractional-part equations at the corners, restricted to the orders in `finiteOrders`.
The arithmetic descent in CornerCap derives the two-angle bound from them. -/
def FiniteCornerFractions : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) →
    ∀ x ∈ polygonCorners k.sides, GaloisCorner k (vertexCounts d.pieces x)

end RegularPolygonTiling
