module

public import RegularPolygonTiling.Classification

@[expose] public section
noncomputable section

namespace RegularPolygonTiling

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

/-- Local vertex angle sums and the two-angle bound and fractional-part
identities for polygon corners (Laczkovich 2021, Theorem 1.2 and Lemma 1.10).
Only the 21 finite search orders enter this interface. -/
def LocalVertexAngleLaws : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    0 < k.a → k.a+k.b+k.c = k.denominator →
    (∀ x ∈ polygonCorners k.sides,
      let v := vertexCounts d.pieces x
      1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧ v.weight k = cornerAngle k.sides ∧
        GaloisCorner k v) ∧
    ∀ x ∈ tilingVertices k.sides d.pieces, x ∉ polygonCorners k.sides →
      (vertexCounts d.pieces x).weight k = 1 ∨ (vertexCounts d.pieces x).weight k = 2

/-- The three published geometric inputs suffice. The finite order list,
vertex multiplicity balances and exclusion of the isosceles tip need no
additional assumption. -/
theorem geometricAngleReduction_of_local_laws (rational : IrregularRationalReduction)
    (large : LargeOrderAngleLaw) (localLaws : LocalVertexAngleLaws) :
    GeometricAngleReduction := by
  intro n s hn hs hnc
  obtain ⟨k,d,e,perm,key,irr⟩ := rational n s hn hs hnc
  subst n
  by_cases finite : k.sides ∈ finiteOrders
  · obtain ⟨hc,ho⟩ := localLaws k finite d key.1 key.2.2.2.1
    exact Or.inr ⟨k,rfl,finite,perm,angleConditions_of_vertex_counts k d.pieces hn.1
      key hc ho irr.1 irr.2.1 irr.2.2⟩
  · have hc : 25 ≤ k.sides ∧ k.sides ≠ 30 ∧ k.sides ≠ 42 := by
      obtain ⟨h,h3,h4,h6⟩ := hn
      simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at finite
      omega
    rcases large k hc.1 hc.2.1 hc.2.2 d with (h|h)|h
    · exact (hnc (Or.inl (perm.symm.trans h))).elim
    · exact (hnc (Or.inr (perm.symm.trans h))).elim
    · exact Or.inl (perm.symm.trans h)

end RegularPolygonTiling
