module

public import RegularPolygonTiling.AngleSearch
public import RegularPolygonTiling.FanGeometry

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

/-- Actual positions of the polygon corners in the Cartesian model. -/
def polygonCorners (n : ℕ) : Finset Point := by
  classical
  exact Finset.univ.image (fun i : Fin n => Fan.vertex n i.val)

private theorem card_polygonCorners (n : ℕ) (hn : 3 ≤ n) : (polygonCorners n).card = n := by
  classical
  unfold polygonCorners
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j eq
  have step := Fan.step_bounds n hn
  let a := Fan.start n i.val
  let b := Fan.start n j.val
  have bounds (k : Fin n) : 0 ≤ Fan.start n k.val ∧ Fan.start n k.val < 2*Real.pi := by
    have lt : (k.val : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
    unfold Fan.start
    have pos : 0 < 2*Fan.halfStep n := by linarith [step.1]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) pos.le,
      (mul_lt_mul_of_pos_right lt pos).trans_eq step.2.2⟩
  have ei : Real.cos (a-b) = 1 := by
    change Fan.ray a = Fan.ray b at eq
    calc
      _ = Fan.dot (Fan.ray a) (Fan.ray b) := (Fan.dot_ray a b).symm
      _ = _ := by rw [eq,Fan.dot_ray,sub_self,Real.cos_zero]
  have ha : 0 ≤ a ∧ a < 2*Real.pi := bounds i
  have hb : 0 ≤ b ∧ b < 2*Real.pi := bounds j
  have e := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*Real.pi)<a-b)
    (by linarith : a-b<2*Real.pi)).mp ei
  have ab : a=b := sub_eq_zero.mp e
  have neq : 2*Fan.halfStep n ≠ 0 := by linarith [step.1]
  apply Fin.ext
  exact_mod_cast (mul_right_cancel₀ neq ab : (i.val : ℝ) = (j.val : ℝ))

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

/-- Each label occurs once on each tile, even if a vertex lies in the interior
of a different tile edge. The same vertex set works for all three counts. -/
theorem total_vertex_counts {m : ℕ} (n : ℕ) (t : Fin m → Triangle) :
    (∑ x ∈ tilingVertices n t, (vertexCounts t x).p) = m ∧
    (∑ x ∈ tilingVertices n t, (vertexCounts t x).q) = m ∧
    (∑ x ∈ tilingVertices n t, (vertexCounts t x).r) = m := by
  classical
  have total (f : Fin m → Point) (h : ∀ i, f i ∈ tilingVertices n t) :
      (∑ x ∈ tilingVertices n t, (Finset.univ.filter (fun i => f i = x)).card) = m := by
    have eq := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := f)
      (t := tilingVertices n t) (fun i _ => h i)
    simpa only [Finset.card_univ,Fintype.card_fin] using eq.symm
  have mem (f : Fin m → Point) (i : Fin m) : f i ∈ Finset.univ.image f :=
    Finset.mem_image_of_mem f (Finset.mem_univ i)
  exact ⟨total (fun j => (t j).p) (fun i => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (mem (fun j => (t j).p) i)))),
    total (fun j => (t j).q) (fun i => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem (fun j => (t j).q) i)))),
    total (fun j => (t j).r) (fun i => Finset.mem_union_right _ (Finset.mem_union_right _
      (mem (fun j => (t j).r) i)))⟩

/-- Assemble the angle-search input from local statements on the actual
vertices. The number of corners and the three balance equations are derived. -/
theorem vertexConditionsWith_of_counts {m : ℕ} (k : Key) (law : Counts → Prop) (t : Fin m → Triangle)
    (hn : 3 ≤ k.sides)
    (hkey : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator ∧
      pack k.sides k.qa k.qb k.qc = k)
    (hc : ∀ x ∈ polygonCorners k.sides,
      let v := vertexCounts t x
      1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧ v.weight k = cornerAngle k.sides ∧ law v)
    (ho : ∀ x ∈ tilingVertices k.sides t, x ∉ polygonCorners k.sides →
      (vertexCounts t x).weight k = 1 ∨ (vertexCounts t x).weight k = 2)
    (hpq : ∃ x ∈ tilingVertices k.sides t, (vertexCounts t x).p ≠ (vertexCounts t x).q)
    (hqr : ∃ x ∈ tilingVertices k.sides t, (vertexCounts t x).q ≠ (vertexCounts t x).r)
    (hrp : ∃ x ∈ tilingVertices k.sides t, (vertexCounts t x).r ≠ (vertexCounts t x).p) :
    VertexConditionsWith k law := by
  classical
  let S := tilingVertices k.sides t
  let C := polygonCorners k.sides
  let U := S \ C
  let f := vertexCounts t
  let corners := C.toList.map f
  let others := U.toList.map f
  have sub : C ⊆ S := Finset.subset_union_left
  have cornerMem {v : Counts} (hv : v ∈ corners) : ∃ x ∈ C, f x = v := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
    exact ⟨x,Finset.mem_toList.mp hx,e⟩
  have otherMem {v : Counts} (hv : v ∈ others) : ∃ x ∈ U, f x = v := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
    exact ⟨x,Finset.mem_toList.mp hx,e⟩
  have allMem {x : Point} (hx : x ∈ S) : f x ∈ corners ++ others := by
    by_cases h : x ∈ C
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr h,rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx,h⟩),rfl⟩
  have sum (g : Counts → ℕ) :
      ((corners ++ others).map g).sum = ∑ x ∈ S, g (f x) := by
    simp only [corners,others,List.map_append,List.sum_append,List.map_map,Finset.sum_map_toList]
    rw [add_comm]
    exact Finset.sum_sdiff sub
  obtain ⟨ap,aq,ar⟩ := total_vertex_counts k.sides t
  obtain ⟨p,p₁,p₂⟩ := hpq
  obtain ⟨q,q₁,q₂⟩ := hqr
  obtain ⟨r,r₁,r₂⟩ := hrp
  refine ⟨hkey.1,hkey.2.1,hkey.2.2.1,hkey.2.2.2.1,hkey.2.2.2.2,corners,others,?_,?_,?_,?_,
    ⟨f p,allMem p₁,p₂⟩,⟨f q,allMem q₁,q₂⟩,⟨f r,allMem r₁,r₂⟩⟩
  · simpa [corners,C] using card_polygonCorners k.sides hn
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := cornerMem hv
    exact hc x hx
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := otherMem hv
    exact ho x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  · exact ⟨(sum Counts.p).trans (ap.trans (aq.symm.trans (sum Counts.q).symm)),
      (sum Counts.q).trans (aq.trans (ar.symm.trans (sum Counts.r).symm))⟩

theorem angleConditions_of_vertex_counts {m : ℕ} (k : Key) (t : Fin m → Triangle)
    (hn : 3 ≤ k.sides)
    (hkey : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator ∧
      pack k.sides k.qa k.qb k.qc = k)
    (hc : ∀ x ∈ polygonCorners k.sides,
      let v := vertexCounts t x
      1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧ v.weight k = cornerAngle k.sides ∧ GaloisCorner k v)
    (ho : ∀ x ∈ tilingVertices k.sides t, x ∉ polygonCorners k.sides →
      (vertexCounts t x).weight k = 1 ∨ (vertexCounts t x).weight k = 2)
    (hpq : ∃ x ∈ tilingVertices k.sides t, (vertexCounts t x).p ≠ (vertexCounts t x).q)
    (hqr : ∃ x ∈ tilingVertices k.sides t, (vertexCounts t x).q ≠ (vertexCounts t x).r)
    (hrp : ∃ x ∈ tilingVertices k.sides t, (vertexCounts t x).r ≠ (vertexCounts t x).p) :
    AngleConditions k :=
  vertexConditionsWith_of_counts k (GaloisCorner k) t hn hkey hc ho hpq hqr hrp

end RegularPolygonTiling
