module

public import RegularPolygonTiling.SourceGeometry

@[expose] public section
noncomputable section
open scoped Classical
namespace RegularPolygonTiling.MismatchRouting
open Set
namespace CutIntervals

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem right_exists (I : CutIntervals ι) (J : CutIntervals κ)
    (same : I.support⊆J.support) (x : ℝ) :
    (∃ i, I.lo i ≤ x ∧ x < I.hi i) → ∃ j, J.lo j ≤ x ∧ x < J.hi j := by
  rintro ⟨i,lo,hi⟩
  apply right_germ J x (I.hi i) hi
  exact fun z hz => same (mem_iUnion.mpr ⟨i,lo.trans hz.1.le,hz.2⟩)

private theorem right_count (I : CutIntervals ι) (x : ℝ) :
    (∑ i, if I.lo i ≤ x ∧ x < I.hi i then (1:ℝ) else 0)=
      (if ∃ i, I.lo i ≤ x ∧ x < I.hi i then 1 else 0) := by
  classical
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ ne
      apply if_neg
      intro hj
      rcases I.ordered j i ne with a|b <;> linarith [hi.1,hi.2,hj.1,hj.2]
    · simp
  · rename_i none
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => none ⟨i,h⟩))

private theorem right_count_eq (I : CutIntervals ι) (J : CutIntervals κ) (same : I.support=J.support) (x : ℝ) :
    (∑ i, if I.lo i ≤ x ∧ x < I.hi i then (1:ℝ) else 0)=
      ∑ j, if J.lo j ≤ x ∧ x < J.hi j then 1 else 0 := by
  classical
  rw [right_count,right_count]
  by_cases h : ∃ i, I.lo i ≤ x ∧ x < I.hi i
  · rw [if_pos h,if_pos (right_exists I J same.le x h)]
  · have h' : ¬ ∃ i, J.lo i ≤ x ∧ x < J.hi i := fun p => h (right_exists J I same.ge x p)
    rw [if_neg h,if_neg h']

private def jump (I : CutIntervals ι) (x : ℝ) : ℝ :=
  ∑ i, ((if I.hi i=x then (1:ℝ) else 0)-(if I.lo i=x then 1 else 0))

private theorem jump_counts (I : CutIntervals ι) (x : ℝ) : jump I x =
    (∑ i,if I.lo i < x ∧ x ≤ I.hi i then (1:ℝ) else 0) -
      ∑ i,if I.lo i ≤ x ∧ x < I.hi i then 1 else 0 := by
  unfold jump
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp := I.positive i
  split_ifs <;> grind

/-- A common closed support determines the signed endpoint multiplicity
at each coordinate, even when the two interval partitions differ. -/
private theorem jump_eq (I : CutIntervals ι) (J : CutIntervals κ) (same : I.support=J.support) (x : ℝ) :
    jump I x=jump J x := by
  rw [jump_counts,jump_counts,right_count_eq I J same x]
  apply congrArg (fun z : ℝ => z-_)
  have rev : I.flip.support=J.flip.support := by
    ext z
    calc
      z∈I.flip.support ↔ -z∈I.support := by simpa using support_flip I (-z)
      _ ↔ -z∈J.support := by rw [same]
      _ ↔ z∈J.flip.support := by simpa using (support_flip J (-z)).symm
  simpa only [flip,neg_le_neg_iff,neg_lt_neg_iff,and_comm] using right_count_eq I.flip J.flip rev (-x)

private theorem expand {α : Type*} [Fintype α] (G : CutIntervals α) (E : Finset ℝ) (φ : ℝ → ℝ)
    (bounds : ∀ i : α,G.lo i∈E ∧ G.hi i∈E) :
    (∑ i : α, (φ (G.hi i)-φ (G.lo i)))=∑ x∈E, φ x*jump G x := by
  classical
  simp only [jump,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp [eq_comm, (bounds i).1,(bounds i).2]

/-- The endpoint telescope holds for arbitrary potentials. In particular
the potential may depend on a field embedding that reverses the order of
intermediate points along an edge. -/
theorem potential_eq (I : CutIntervals ι) (J : CutIntervals κ) (same : I.support=J.support) (φ : ℝ→ℝ) :
    (∑ i, (φ (I.hi i)-φ (I.lo i)))=∑ j, (φ (J.hi j)-φ (J.lo j)) := by
  classical
  let E := (Finset.univ.image I.lo ∪ Finset.univ.image I.hi) ∪
    (Finset.univ.image J.lo ∪ Finset.univ.image J.hi)
  rw [expand I E φ (by intro i; simp [E]),expand J E φ (by intro i; simp [E])]
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun z => φ x*z) (jump_eq I J same x))

end CutIntervals

/-- Edge banks agree on a supporting line across *different* triangulations
of the same polygon. Vertex-only contacts cannot contribute whole sides. -/
theorem bank_exposed_subset {n : ℕ} (d e : RealDissection n) (f : Point →ₗ[ℝ] ℝ) (nf : f≠0)
    (c : ℝ) (lim : ∀ z∈polygon n, f z ≤ c) : bank d.pieces f c⊆bank e.pieces f c := by
  classical
  intro x hx
  obtain ⟨i,h⟩ := mem_iUnion.mp hx
  obtain ⟨l,h⟩ := mem_iUnion.mp h
  obtain ⟨bankI,loc⟩ := mem_iUnion.mp h
  let u := fromEnd (d.pieces i) l
  let v := toEnd (d.pieces i) l
  let V := ⋃ j : Fin e.count, (e.pieces j).vertices
  have finite : V.Finite := Set.finite_iUnion (fun j => by simp [Triangle.vertices])
  have diff : u≠v := Leaves.ne (EdgeIndex.nd d i) (show Leaves (d.pieces i) l u v from Or.inl ⟨rfl,rfl⟩)
  have isIn {m : ℕ} {p : Fin m → Triangle} (cover : (⋃ j,(p j).region)=polygon n) (j : Fin m) :
      (p j).region⊆polygon n := by
        rw [← cover]
        exact subset_iUnion (fun j => (p j).region) j
  have src := ends_members (d.pieces i) l
  have pu := isIn d.covers i (subset_convexHull ℝ _ src.1)
  have pv := isIn d.covers i (subset_convexHull ℝ _ src.2)
  apply close_segment u v diff (bank e.pieces f c) V (bank_closed _ _ _) finite _ loc
  intro z inside away
  have inz := (convex_convexHull ℝ _).segment_subset pu pv (openSegment_subset_segment ℝ u v inside)
  have fz : f z=c := by
    rw [openSegment_eq_image_lineMap] at inside
    obtain ⟨t,_,eq⟩ := inside
    rw [← eq,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      bankI.1,bankI.2.1]; ring
  change z ∈ polygon n at inz
  rw [← e.covers] at inz
  obtain ⟨j,jz⟩ := mem_iUnion.mp inz
  have sup : ∀ y∈(e.pieces j).region,f y ≤ c := fun y h => lim y (isIn e.covers j h)
  obtain ⟨a,b,w,edge,atEdge,fa,fb⟩ := face_through_nonvertex _ (EdgeIndex.nd e j) f nf c sup z jz fz
    (fun h => away (mem_iUnion.mpr ⟨j,h⟩))
  exact mem_bank j edge (openSegment_subset_segment ℝ a b atEdge) f c fa fb sup


def bankPotential {n : ℕ} (d : RealDissection n) {f : Point →ₗ[ℝ] ℝ} {c : ℝ}
    (nf : f≠0) (F : CutChart f c) (φ : ℝ→ℝ) : ℝ := by
  classical
  letI : Fintype (EdgeIndex d f c) := Fintype.ofFinite _
  exact ∑ e : EdgeIndex d f c, (φ (EdgeIndex.hi F e)-φ (EdgeIndex.lo F e))

private theorem potentials_same {n : ℕ} (d e : RealDissection n)
    {f g : Point →ₗ[ℝ] ℝ} {c b : ℝ} (nf : f≠0) (ng : g≠0)
    (F : CutChart f c) (G : CutChart g b) (axis : F.axis=G.axis)
    (same : bank d.pieces f c=bank e.pieces g b) (φ : ℝ→ℝ) :
    bankPotential d nf F φ=bankPotential e ng G φ := by
  classical
  letI : Fintype (EdgeIndex d f c) := Fintype.ofFinite _
  letI : Fintype (EdgeIndex e g b) := Fintype.ofFinite _
  unfold bankPotential
  apply CutIntervals.potential_eq (EdgeIndex.intervals (d:=d) F nf) (EdgeIndex.intervals (d:=e) G ng)
  rw [EdgeIndex.interval_support,EdgeIndex.interval_support,axis,same]

private theorem no_bank {n : ℕ} (d : RealDissection n) {f : Point →ₗ[ℝ] ℝ} {c : ℝ}
    (nf : f≠0) (none : ¬ ∃ w∈polygon n, f w < c) : bank d.pieces f c=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,h⟩ := mem_iUnion.mp hx
  obtain ⟨l,hl⟩ := mem_iUnion.mp h
  obtain ⟨edge,_⟩ := mem_iUnion.mp hl
  exact none (strict_bank (d:=d) nf edge)

/-- The difference of the two oriented edge-bank potentials is independent
of the triangular dissection on every line. -/
theorem signed_bank_potential {n : ℕ} (d e : RealDissection n)
    {f : Point →ₗ[ℝ] ℝ} {c : ℝ} (nf : f≠0) (F : CutChart f c) (φ : ℝ→ℝ) :
    bankPotential d nf F φ-bankPotential d (neg_ne_zero.mpr nf) F.opposite φ =
    bankPotential e nf F φ-bankPotential e (neg_ne_zero.mpr nf) F.opposite φ := by
  have ng := neg_ne_zero.mpr nf
  by_cases ab : ∃ w∈polygon n,c < f w
  · by_cases bl : ∃ w∈polygon n,f w < c
    · have vd := potentials_same d d nf ng F F.opposite rfl (banks_equal d f nf c ab bl) φ
      have ve := potentials_same e e nf ng F F.opposite rfl (banks_equal e f nf c ab bl) φ
      rw [vd,ve,sub_self,sub_self]
    · have lim : ∀ w∈polygon n, (-f) w≤-c := fun w hw =>
        neg_le_neg (le_of_not_gt (fun h => bl ⟨w,hw,h⟩))
      have below := potentials_same d e nf nf F F rfl ((no_bank d nf bl).trans (no_bank e nf bl).symm) φ
      have above := potentials_same d e ng ng F.opposite F.opposite rfl
        (Subset.antisymm (bank_exposed_subset d e (-f) ng (-c) lim) (bank_exposed_subset e d (-f) ng (-c) lim)) φ
      rw [below,above]
  · have lim : ∀ w∈polygon n, f w ≤ c := fun w hw => le_of_not_gt (fun h => ab ⟨w,hw,h⟩)
    have none : ¬∃ w∈polygon n,(-f) w < -c := by
      rintro ⟨w,hw,lt⟩
      exact ab ⟨w,hw,neg_lt_neg_iff.mp lt⟩
    have below := potentials_same d e nf nf F F rfl
      (Subset.antisymm (bank_exposed_subset d e f nf c lim) (bank_exposed_subset e d f nf c lim)) φ
    have above := potentials_same d e ng ng F.opposite F.opposite rfl
      ((no_bank d ng none).trans (no_bank e ng none).symm) φ
    rw [below,above]

end RegularPolygonTiling.MismatchRouting
