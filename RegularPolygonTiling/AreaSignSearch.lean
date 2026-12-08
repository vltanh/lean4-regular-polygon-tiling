module

public import RegularPolygonTiling.AreaSign
public import RegularPolygonTiling.LocalVertexWeights

@[expose] public section

namespace RegularPolygonTiling

private instance (k : Key) (v : Counts) : Decidable (GaloisCorner k v) := by
  unfold GaloisCorner
  infer_instance

private def ordinary (k : Key) (v : Counts) : Prop :=
  1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧ v.weight k = cornerAngle k.sides

private instance (k : Key) (v : Counts) : Decidable (ordinary k v) := by unfold ordinary; infer_instance

/-- On the finite candidate set, the sign of the conjugated area equation
and the ordinary corner weight imply the fractional-part identities. -/
private def signImpliesCorners (n : ℕ) (batch : Fin 8) : Bool :=
  (rawKeysBatch n batch).dedup.all fun k => !areaSignTest k || (profiles 2 2 2).all fun v =>
    decide (ordinary k v → GaloisCorner k v)

section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem sign_corners_5 (b : Fin 8) : signImpliesCorners 5 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_7 (b : Fin 8) : signImpliesCorners 7 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_8 (b : Fin 8) : signImpliesCorners 8 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_9 (b : Fin 8) : signImpliesCorners 9 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_10 (b : Fin 8) : signImpliesCorners 10 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_11 (b : Fin 8) : signImpliesCorners 11 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_12 (b : Fin 8) : signImpliesCorners 12 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_13 (b : Fin 8) : signImpliesCorners 13 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_14 (b : Fin 8) : signImpliesCorners 14 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_15 (b : Fin 8) : signImpliesCorners 15 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_16 (b : Fin 8) : signImpliesCorners 16 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_17 (b : Fin 8) : signImpliesCorners 17 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_18 (b : Fin 8) : signImpliesCorners 18 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_19 (b : Fin 8) : signImpliesCorners 19 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_20 (b : Fin 8) : signImpliesCorners 20 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_21 (b : Fin 8) : signImpliesCorners 21 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_22 (b : Fin 8) : signImpliesCorners 22 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_23 (b : Fin 8) : signImpliesCorners 23 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_24 (b : Fin 8) : signImpliesCorners 24 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_30 (b : Fin 8) : signImpliesCorners 30 b = true := by
  fin_cases b <;> decide +kernel
private theorem sign_corners_42 (b : Fin 8) : signImpliesCorners 42 b = true := by
  fin_cases b <;> decide +kernel
end

private theorem sign_implies_corners (n : ℕ) (h : n ∈ finiteOrders) (b : Fin 8) :
    signImpliesCorners n b = true := by
  simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sign_corners_5 b
  · exact sign_corners_7 b
  · exact sign_corners_8 b
  · exact sign_corners_9 b
  · exact sign_corners_10 b
  · exact sign_corners_11 b
  · exact sign_corners_12 b
  · exact sign_corners_13 b
  · exact sign_corners_14 b
  · exact sign_corners_15 b
  · exact sign_corners_16 b
  · exact sign_corners_17 b
  · exact sign_corners_18 b
  · exact sign_corners_19 b
  · exact sign_corners_20 b
  · exact sign_corners_21 b
  · exact sign_corners_22 b
  · exact sign_corners_23 b
  · exact sign_corners_24 b
  · exact sign_corners_30 b
  · exact sign_corners_42 b

/-- The corner multiplicity input for congruent triangles. The finite-order
argument recovers all needed conjugacy equations from the area itself. -/
def FiniteCornerCap : Prop :=
  ∀ (k : Key), k.sides ∈ finiteOrders → (d : LabelledDissection k) →
    (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) →
    ∀ x ∈ polygonCorners k.sides, let v := vertexCounts d.pieces x
      v.p+v.q+v.r ≤ 2

/-- Actual local angles and the area equation suffice to recover the full
finite-order conditions once the number of incident corner tiles is bounded. -/
theorem finite_conditions_from_area (cap : FiniteCornerCap) (k : Key) (hn : 3 ≤ k.sides)
    (finite : k.sides ∈ finiteOrders) (d : LabelledDissection k)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator ∧
      pack k.sides k.qa k.qb k.qc = k) (irr : d.irregular) : AngleConditions k := by
  let base := And.intro key.1 (And.intro key.2.1 (And.intro key.2.2.1 key.2.2.2.1))
  obtain ⟨hc,ho⟩ := labelled_vertex_weights k d hn
  have simple (x : Point) (hx : x ∈ polygonCorners k.sides) : ordinary k (vertexCounts d.pieces x) :=
    ⟨(hc x hx).1,cap k finite d base x hx,(hc x hx).2⟩
  have weak : VertexConditionsWith k (fun _ => True) := by
    apply vertexConditionsWith_of_counts k _ d.pieces hn key _ ho irr.1 irr.2.1 irr.2.2
    intro x hx
    obtain ⟨lo,hi,eq⟩ := simple x hx
    exact ⟨lo,hi,eq,trivial⟩
  have raw := raw_complete_with k (by omega) _ weak
  change k ∈ ((List.finRange 8).flatMap (rawKeysBatch k.sides)).dedup at raw
  obtain ⟨batch, _, member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp raw)
  have chk := List.all_eq_true.mp (sign_implies_corners k.sides finite batch) k
    (List.mem_dedup.mpr member)
  rw [actual_area_sign k d hn base] at chk
  simp only [Bool.not_true,Bool.false_or] at chk
  apply angleConditions_of_vertex_counts k d.pieces hn key _ ho irr.1 irr.2.1 irr.2.2
  intro x hx
  let v := vertexCounts d.pieces x
  obtain ⟨lo,hi,eq⟩ := simple x hx
  have mem : v ∈ profiles 2 2 2 := in_profiles v 2 2 2 (by change v.p+v.q+v.r ≤ 2 at hi; omega)
    (by change v.p+v.q+v.r ≤ 2 at hi; omega) (by change v.p+v.q+v.r ≤ 2 at hi; omega)
  exact ⟨lo,hi,eq,(of_decide_eq_true (List.all_eq_true.mp chk v mem)) (simple x hx)⟩

/-- The published reduction for large orders and the finite corner cap have
distinct roles. Conjugacy for the finite search follows from the area identity. -/
theorem geometricAngleReduction_from_area (rational : IrregularRationalReduction)
    (large : LargeOrderAngleLaw) (cap : FiniteCornerCap) : GeometricAngleReduction := by
  intro n s hn hs nc
  obtain ⟨k,d,eq,perm,key,irr⟩ := rational n s hn hs nc
  subst n
  by_cases hf : k.sides ∈ finiteOrders
  · exact Or.inr ⟨k,rfl,hf,perm,finite_conditions_from_area cap k hn.1 hf d key irr⟩
  · have bound : 25 ≤ k.sides ∧ k.sides ≠ 30 ∧ k.sides ≠ 42 := by
      obtain ⟨_,_,_,_⟩ := hn
      simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at hf
      omega
    rcases large k bound.1 bound.2.1 bound.2.2 d with (h|h)|h
    · exact (nc (Or.inl (perm.symm.trans h))).elim
    · exact (nc (Or.inr (perm.symm.trans h))).elim
    · exact Or.inl (perm.symm.trans h)

end RegularPolygonTiling
