module

public import RegularPolygonTiling.CapFreeSearch
public import RegularPolygonTiling.FirstCornerConjugacy
public import RegularPolygonTiling.OneCornerLaw

@[expose] public section
namespace RegularPolygonTiling
namespace BoundedOrders

private def balanceWitnesses : List (Key × ℤ × ℤ) := [
  (⟨5,3,6,11,20⟩,1,2), (⟨5,9,10,11,30⟩,1,0),
  (⟨7,1,5,8,14⟩,3,1), (⟨7,8,15,19,42⟩,-4,3),
  (⟨12,1,1,2,4⟩,-4,3), (⟨12,1,2,5,8⟩,-4,3),
  (⟨15,8,9,13,30⟩,-4,3), (⟨21,11,12,19,42⟩,-4,3),
  (⟨30,7,9,14,30⟩,1,-3)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem balanceWitnesses_valid :
    balanceWitnesses.all (fun (k,s,t) => CapFree.balanceObstructionFor s t k) = true := by
  decide +kernel

private def listed (k : Key) : Prop :=
  CanonicalQ k ∨ TipShape k ∨ k ∈ records.map Record.key ∨ k ∈ extraAreaKeys ∨
    k ∈ largeAreaKeys

private instance (k : Key) : Decidable (listed k) := by unfold listed; infer_instance

private def badResidues (k : Key) (j : ℕ) : Bool :=
  decide (2*(j%k.sides) < k.sides ∧ (j.Coprime (Area.order k)) ∧
    (j*k.a)%k.denominator+(j*k.b)%k.denominator+(j*k.c)%k.denominator ≠ k.denominator)

/-- The indices supply sufficient witnesses for the finite lists. An index
is used only when it is a unit in the positive half of the polygon circle. -/
private def smallIndices : List ℕ := [73,23,97,47,41,43,53,31,67,35,37,29,17,5,3,19,21]

private def halfIndices (n : ℕ) : List ℕ :=
  [23,2*n+1,2*n+5,2*n+3,n+4,n+7,n/5+1,n/5+2,n+9,n+2,n+1,
    n/5+4,13,n/5+5,2*n+11,2*n+7,17,n+6,n+5,n+10,n/4-4]

private def checked (indices : List ℕ) (k : Key) : Bool :=
  decide (listed k) || indices.any (badResidues k) ||
    balanceWitnesses.any (fun w => decide (w.1=k))

private theorem listed_of_checked (k : Key) (d : LabelledDissection k) (hn : AllowedOrder k.sides)
    (key : CapFree.keydata k) (indices : List ℕ) (h : checked indices k = true) : listed k := by
  simp only [checked,Bool.or_eq_true_iff,decide_eq_true_eq] at h
  rcases h with (h|residue)|balance
  · exact h
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp residue
    obtain ⟨half,unit,ne⟩ : 2*(j%k.sides) < k.sides ∧ j.Coprime (Area.order k) ∧
        (j*k.a)%k.denominator+(j*k.b)%k.denominator+(j*k.c)%k.denominator ≠ k.denominator :=
      of_decide_eq_true bad
    exact (ne (area_residue_sum k d hn.1 key j unit half)).elim
  · obtain ⟨⟨w,s,t⟩,mem,eq⟩ := List.any_eq_true.mp balance
    have he : w=k := of_decide_eq_true eq
    subst w
    have invalid : CapFree.balanceObstructionFor s t k = true :=
      List.all_eq_true.mp balanceWitnesses_valid (k,s,t) mem
    exact (CapFree.obstruction_impossible s t k d hn key invalid).elim

private def smallTest (n : ℕ) (batch : Fin 8) : Bool :=
  (rawKeysBatch n batch).dedup.all (checked smallIndices)

private def halfTest (n : ℕ) : Bool :=
  (HalfCorner.templates n).dedup.all (checked (halfIndices n))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem small_test (n : ℕ) (hn : AllowedOrder n) (upper : n ≤ 24) (batch : Fin 8) :
    smallTest n batch = true := by
  obtain ⟨_,_,_,_⟩ := hn
  interval_cases n <;> first | contradiction | (fin_cases batch <;> decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem half_test (n : ℕ) (lo : 25 ≤ n) (hi : n ≤ 420) : halfTest n = true := by
  interval_cases n <;> decide +kernel

private theorem firstCorner_cap (k : Key) (d : LabelledDissection k) (hn : AllowedOrder k.sides)
    (key : CapFree.keydata k) :
    let v := vertexCounts d.pieces (Fan.vertex k.sides 0)
    v.p+v.q+v.r ≤ 2 := by
  let v := vertexCounts d.pieces (Fan.vertex k.sides 0)
  have gal := ConjugateTiling.first_corner_galois k d hn.1 key
  have b := key.1.trans_le key.2.1
  have c := b.trans_le key.2.2.1
  by_cases large : 7 ≤ k.sides
  · exact CornerArithmetic.cap_with_test k v (CornerArithmetic.order_test_of_seven_le _ large)
      (by omega) key.1 b c key.2.2.2 gal
  · obtain ⟨_,_,_,_⟩ := hn
    have eq : k.sides=5 := by omega
    exact corner_cap_of_galois k v (by rw [eq]; decide) key.1 b c key.2.2.2 gal

private theorem firstCorner_mem (n : ℕ) (hn : 0 < n) :
    Fan.vertex n 0 ∈ polygonCorners n :=
  Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩

private theorem small_candidate (k : Key) (d : LabelledDissection k)
    (hn : AllowedOrder k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator ∧
      pack k.sides k.qa k.qb k.qc=k) (irr : d.irregular) :
    ∃ batch, k ∈ rawKeysBatch k.sides batch := by
  classical
  let data : CapFree.keydata k := ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1⟩
  let S := CapFree.asSystem k d hn data irr
  let v := vertexCounts d.pieces
  let M := tilingVertices k.sides d.pieces
  let rows := M.toList.map v
  have pos : 0 < k.sides := by have := hn.1; omega
  let x := Fan.vertex k.sides 0
  obtain ⟨lo,weight⟩ := (labelled_vertex_weights k d hn.1).1 x (firstCorner_mem _ pos)
  have hi := firstCorner_cap k d hn data
  obtain ⟨hp,hq,hr⟩ := total_vertex_counts k.sides d.pieces
  have sum (f : Counts → ℕ) : (rows.map f).sum = ∑ y ∈ M, f (v y) := by
    simp only [rows,List.map_map,Finset.sum_map_toList,Function.comp_def]
  have mem (y : Point) (hy : y ∈ M) : v y ∈ rows :=
    List.mem_map.mpr ⟨y,Finset.mem_toList.mpr hy,rfl⟩
  have uneven (f g : Counts → ℕ) (h : ∃ y ∈ M, f (v y) ≠ g (v y)) :
      ∃ w ∈ rows, f w ≠ g w := by
    obtain ⟨y,hy,ne⟩ := h
    exact ⟨v y,mem y hy,ne⟩
  apply raw_candidate_batch k pos key (seeds_of_corner k (v x) S.sum lo hi weight) rows _
    ⟨(sum _).trans (hp.trans (hq.symm.trans (sum _).symm)),
      (sum _).trans (hq.trans (hr.symm.trans (sum _).symm))⟩
    (uneven _ _ irr.1) (uneven _ _ irr.2.1) (uneven _ _ irr.2.2)
  intro w hw
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
  rw [← CapFree.expands]
  exact S.weight y (Finset.mem_toList.mp hy)

/-- At an allowed order up to 420 the first conjugate corner gives a finite
candidate list, with the area and vertex balance tests applied to its keys. -/
theorem alternatives (k : Key) (d : LabelledDissection k) (hn : AllowedOrder k.sides)
    (upper : k.sides ≤ 420)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator ∧
      pack k.sides k.qa k.qb k.qc=k) (irr : d.irregular) :
    CanonicalQ k ∨ TipShape k ∨ k ∈ records.map Record.key ∨ k ∈ extraAreaKeys ∨
      k ∈ largeAreaKeys := by
  let data : CapFree.keydata k := ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1⟩
  by_cases small : k.sides ≤ 24
  · obtain ⟨batch,mem⟩ := small_candidate k d hn key irr
    exact listed_of_checked k d hn data smallIndices
      (List.all_eq_true.mp (small_test k.sides hn small batch) k (List.mem_dedup.mpr mem))
  · have lo : 25 ≤ k.sides := by omega
    have pos : 0 < k.sides := by omega
    have corner : ∃ x∈polygonCorners k.sides, let v := vertexCounts d.pieces x
        v.p+v.q+v.r ≤ 2 :=
      ⟨Fan.vertex k.sides 0,firstCorner_mem _ pos,firstCorner_cap k d hn data⟩
    rcases canonical_or_half_of_one_corner k d lo data irr corner with canon|half
    · exact Or.inl canon
    · have mem := half_corner_templates k d lo key irr half
      exact listed_of_checked k d hn data (halfIndices k.sides)
        (List.all_eq_true.mp (half_test k.sides lo upper) k (List.mem_dedup.mpr mem))

end BoundedOrders
end RegularPolygonTiling
