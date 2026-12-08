module

public import RegularPolygonTiling.ConjugateArea
public import RegularPolygonTiling.LocalVertexWeights

@[expose] public section

namespace RegularPolygonTiling

/-- The sign of sin(πp/d), using quotient and remainder of the angle index. -/
def halfTurnSign (p d : ℕ) : ℤ :=
  if p % d = 0 then 0 else (-1 : ℤ)^(p/d)

private theorem halfTurnScale (p d : ℕ) (hd : 0 < d) :
    ∃ u : ℝ, 0 < u ∧ Real.sin (Real.pi*(p:ℝ)/d) = (halfTurnSign p d : ℝ)*u := by
  let r := p%d
  let q := p/d
  have dn : (0:ℝ) < d := by exact_mod_cast hd
  have decomp : (p:ℝ) = (r:ℝ)+(q:ℝ)*(d:ℝ) := by
    exact_mod_cast (show p = r+q*d by simpa [r,q,Nat.mul_comm] using (Nat.mod_add_div p d).symm)
  have phase : Real.pi*(p:ℝ)/d = Real.pi*(r:ℝ)/d + (q:ℝ)*Real.pi := by
    rw [decomp]; field_simp [dn.ne']; ring
  rw [phase,Real.sin_add_nat_mul_pi]
  by_cases z : r=0
  · refine ⟨1,by norm_num,?_⟩
    simp [halfTurnSign,show p%d=0 from z,z]
  · have rp : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero z
    have bound : (r:ℝ) < d := by exact_mod_cast Nat.mod_lt p hd
    refine ⟨Real.sin (Real.pi*(r:ℝ)/d),Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ dn).mpr (mul_lt_mul_of_pos_left bound Real.pi_pos)),?_⟩
    simp [halfTurnSign,show p%d≠0 from z,q]

def signProduct (k : Key) (j : ℕ) : ℤ :=
  halfTurnSign (2*j) k.sides * halfTurnSign (j*k.a) k.denominator *
    halfTurnSign (j*k.b) k.denominator * halfTurnSign (j*k.c) k.denominator

def areaSignTest (k : Key) : Bool :=
  (List.range (Area.order k)).all fun j =>
    decide (Nat.Coprime j (Area.order k) → 0 ≤ signProduct k j)

theorem actual_sign_product (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator)
    (j : ℕ) (cop : Nat.Coprime j (Area.order k)) : 0 ≤ signProduct k j := by
  have dpos : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
  obtain ⟨x,hx,ex⟩ := halfTurnScale (2*j) k.sides (by omega)
  obtain ⟨a,ha,ea⟩ := halfTurnScale (j*k.a) k.denominator dpos
  obtain ⟨b,hb,eb⟩ := halfTurnScale (j*k.b) k.denominator dpos
  obtain ⟨c,hc,ec⟩ := halfTurnScale (j*k.c) k.denominator dpos
  have h := area_conjugate_sign k d hn key j cop
  push_cast at ex ea eb ec
  rw [show 2*Real.pi*(j:ℝ) = Real.pi*(2*(j:ℝ)) by ring,
      show Real.pi*(j:ℝ)*k.a = Real.pi*((j:ℝ)*k.a) by ring,
      show Real.pi*(j:ℝ)*k.b = Real.pi*((j:ℝ)*k.b) by ring,
      show Real.pi*(j:ℝ)*k.c = Real.pi*((j:ℝ)*k.c) by ring,ex,ea,eb,ec] at h
  have signed : 0 ≤ (signProduct k j : ℝ)*(x*a*b*c) := by
    unfold signProduct
    push_cast
    convert h using 1 <;> ring
  exact_mod_cast (nonneg_of_mul_nonneg_left signed (by positivity : 0 < x*a*b*c))

theorem actual_area_sign (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) :
    areaSignTest k = true := by
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (actual_sign_product k d hn key j)

private instance (k : Key) (v : Counts) : Decidable (GaloisCorner k v) := by
  unfold GaloisCorner
  infer_instance

private def ordinary (k : Key) (v : Counts) : Prop :=
  1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧ v.weight k = cornerAngle k.sides

private instance (k : Key) (v : Counts) : Decidable (ordinary k v) := by unfold ordinary; infer_instance

/-- On the finite candidate set, the sign of the conjugated area equation
and the ordinary corner weight imply the fractional-part identities. -/
private def signImpliesCorners (n : ℕ) : Bool :=
  (rawKeys n).all fun k => !areaSignTest k || (profiles 2 2 2).all fun v =>
    decide (ordinary k v → GaloisCorner k v)

section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem sign_corners_5 : signImpliesCorners 5 = true := by decide +kernel
private theorem sign_corners_7 : signImpliesCorners 7 = true := by decide +kernel
private theorem sign_corners_8 : signImpliesCorners 8 = true := by decide +kernel
private theorem sign_corners_9 : signImpliesCorners 9 = true := by decide +kernel
private theorem sign_corners_10 : signImpliesCorners 10 = true := by decide +kernel
private theorem sign_corners_11 : signImpliesCorners 11 = true := by decide +kernel
private theorem sign_corners_12 : signImpliesCorners 12 = true := by decide +kernel
private theorem sign_corners_13 : signImpliesCorners 13 = true := by decide +kernel
private theorem sign_corners_14 : signImpliesCorners 14 = true := by decide +kernel
private theorem sign_corners_15 : signImpliesCorners 15 = true := by decide +kernel
private theorem sign_corners_16 : signImpliesCorners 16 = true := by decide +kernel
private theorem sign_corners_17 : signImpliesCorners 17 = true := by decide +kernel
private theorem sign_corners_18 : signImpliesCorners 18 = true := by decide +kernel
private theorem sign_corners_19 : signImpliesCorners 19 = true := by decide +kernel
private theorem sign_corners_20 : signImpliesCorners 20 = true := by decide +kernel
private theorem sign_corners_21 : signImpliesCorners 21 = true := by decide +kernel
private theorem sign_corners_22 : signImpliesCorners 22 = true := by decide +kernel
private theorem sign_corners_23 : signImpliesCorners 23 = true := by decide +kernel
private theorem sign_corners_24 : signImpliesCorners 24 = true := by decide +kernel
private theorem sign_corners_30 : signImpliesCorners 30 = true := by decide +kernel
private theorem sign_corners_42 : signImpliesCorners 42 = true := by decide +kernel
end

private theorem sign_implies_corners (n : ℕ) (h : n ∈ finiteOrders) : signImpliesCorners n = true := by
  simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sign_corners_5
  · exact sign_corners_7
  · exact sign_corners_8
  · exact sign_corners_9
  · exact sign_corners_10
  · exact sign_corners_11
  · exact sign_corners_12
  · exact sign_corners_13
  · exact sign_corners_14
  · exact sign_corners_15
  · exact sign_corners_16
  · exact sign_corners_17
  · exact sign_corners_18
  · exact sign_corners_19
  · exact sign_corners_20
  · exact sign_corners_21
  · exact sign_corners_22
  · exact sign_corners_23
  · exact sign_corners_24
  · exact sign_corners_30
  · exact sign_corners_42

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
  have chk := List.all_eq_true.mp (sign_implies_corners k.sides finite) k raw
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
