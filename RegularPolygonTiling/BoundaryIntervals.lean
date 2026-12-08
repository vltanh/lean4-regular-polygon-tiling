module

public import RegularPolygonTiling.FirstPolygonSide

@[expose] public section
noncomputable section

namespace RegularPolygonTiling

open Set

/-- The three ways an ordered segment can be an entire side of a tile.
The apex is retained so its angles can be measured at the boundary endpoints. -/
def IsTileEdge (t : Triangle) (x y z : Point) : Prop :=
  [x,y,z].Perm [t.p,t.q,t.r]

private theorem permRotate {α : Type*} (a b c : α) : [b,c,a].Perm [a,b,c] :=
  (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)

/-- A tile's intersection with the boundary chord in its oriented affine
coordinate. An empty intersection is represented by an interval with lo > hi.
A singleton has lo = hi. -/
structure ChordPartition {m : ℕ} (p : Fin m → Triangle) (a b : Point) where
  lo : Fin m → ℝ
  hi : Fin m → ℝ
  cover : (⋃ i, Icc (lo i) (hi i)) = Icc (0:ℝ) 1
  disjoint : ∀ i j, i ≠ j → (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Subsingleton
  tileEdge : ∀ i, lo i < hi i → ∃ z,
    IsTileEdge (p i) (AffineMap.lineMap a b (lo i)) (AffineMap.lineMap a b (hi i)) z ∧
    (p i).region ∩ segment ℝ a b =
      segment ℝ (AffineMap.lineMap a b (lo i)) (AffineMap.lineMap a b (hi i))

/-- Build a partition of an exposed polygon side from the actual triangle
intersections. This records the tile indices even in the presence of T-junctions. -/
theorem chordPartition_exists {m n : ℕ} (t : Triangle) (ht : t.nondegenerate)
    (p : Fin m → Triangle) (con : ∀ i, (p i).congruent t)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (p i).region) (interior (p j).region))
    (cover : (⋃ i, (p i).region) = polygon n) (a b : Point) (hab : a ≠ b)
    (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) (sup : ∀ x ∈ polygon n, f x ≤ c)
    (face : polygon n ∩ {x | f x=c} = segment ℝ a b) :
    Nonempty (ChordPartition p a b) := by
  classical
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap a b
  have inj : Function.Injective L := AffineMap.lineMap_injective ℝ hab
  let S := fun i : Fin m => (p i).region ∩ {x | f x = c}
  let I := fun i : Fin m => L ⁻¹' S i
  have ins (i : Fin m) : (p i).region ⊆ polygon n := by
    rw [← cover]
    exact subset_iUnion (fun j : Fin m => (p j).region) i
  have nd (i : Fin m) : (p i).nondegenerate := by
    apply sub_ne_zero.mp
    change (p i).cross ≠ 0
    intro e
    have h := abs_cross_of_congruent (con i)
    rw [e,abs_zero] at h
    exact (sub_ne_zero.mpr ht) (abs_eq_zero.mp h.symm)
  have own (i : Fin m) : S i ⊆ segment ℝ a b := by
    rw [← face]; exact fun x hx => ⟨ins i hx.1,hx.2⟩
  have same (i : Fin m) : (p i).region ∩ segment ℝ a b = S i := by
    rw [← face]
    exact Set.Subset.antisymm (fun x hx => ⟨hx.1,hx.2.2⟩)
      (fun x hx => ⟨hx.1,ins i hx.1,hx.2⟩)
  have union : ⋃ i, I i = Icc (0:ℝ) 1 := by
    have cov : ⋃ i, S i = segment ℝ a b := by
      rw [← face,← cover]
      ext x
      simp [S,exists_and_right]
    change (⋃ i, L ⁻¹' S i) = _
    rw [← Set.preimage_iUnion,cov,segment_eq_image_lineMap]
    exact Set.preimage_image_eq _ inj
  have pieces (i : Fin m) : ∃ l r : ℝ, I i = Icc l r ∧
      (l < r → ∃ z, IsTileEdge (p i) (L l) (L r) z ∧
        (p i).region ∩ segment ℝ a b = segment ℝ (L l) (L r)) := by
    have oriented (x y z : Point) (ee : IsTileEdge (p i) x y z) (se : S i = segment ℝ x y) :
        ∃ l r : ℝ, I i = Icc l r ∧ (l < r → ∃ z,
          IsTileEdge (p i) (L l) (L r) z ∧
          (p i).region ∩ segment ℝ a b = segment ℝ (L l) (L r)) := by
      have hx := own i (se.symm ▸ left_mem_segment ℝ x y)
      have hy := own i (se.symm ▸ right_mem_segment ℝ x y)
      rw [segment_eq_image_lineMap] at hx hy
      obtain ⟨u,_,rfl⟩ := hx
      obtain ⟨v,_,rfl⟩ := hy
      have pre : I i = segment ℝ u v := by
        change L ⁻¹' S i = _
        rw [se,← image_segment ℝ L,Set.preimage_image_eq _ inj]
      rcases le_total u v with h|h
      · exact ⟨u,v,by rw [pre,segment_eq_Icc h],fun _ => ⟨z,ee,(same i).trans se⟩⟩
      · refine ⟨v,u,by rw [pre,segment_symm,segment_eq_Icc h],fun _ => ⟨z,?_,?_⟩⟩
        · exact (List.Perm.swap _ _ _).trans ee
        · rw [same,se,segment_symm]
    rcases triangle_face_cases (p i) (nd i) f hf c (fun x h => sup x (ins i h))
        with one|e|e|e
    · have si : (I i).Subsingleton := fun _ hx _ hy => inj (one hx hy)
      rcases (I i).eq_empty_or_nonempty with empty|⟨u,hu⟩
      · exact ⟨1,0,by rw [empty,Icc_eq_empty_of_lt (by norm_num : (0:ℝ) < 1)],by norm_num⟩
      · refine ⟨u,u,?_,by simp⟩
        rw [Icc_self]
        ext v
        exact ⟨fun hv => si hv hu,fun hv => (mem_singleton_iff.mp hv).symm ▸ hu⟩
    · exact oriented _ _ _ (permRotate _ _ _) e
    · exact oriented _ _ _ ((permRotate _ _ _).trans (permRotate _ _ _)) e
    · exact oriented _ _ _ (List.Perm.refl _) e
  choose lo hi intervals tiles using pieces
  refine ⟨⟨lo,hi,?_,?_,tiles⟩⟩
  · simpa only [intervals] using union
  · intro i j hij x hx y hy
    simp only [← intervals] at hx hy
    apply inj
    exact shared_face_subsingleton (p i) (p j) (nd i) (nd j) (pack i j hij)
      f hf c (fun u hu => sup u (ins i hu)) (fun u hu => sup u (ins j hu))
      ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩ ⟨⟨hy.1.1,hy.2.1⟩,hy.1.2⟩

namespace ChordPartition
variable {m : ℕ} {p : Fin m → Triangle} {a b : Point} (d : ChordPartition p a b)

theorem bounds (i : Fin m) (h : d.lo i ≤ d.hi i) : 0 ≤ d.lo i ∧ d.hi i ≤ 1 := by
  have inc : Icc (d.lo i) (d.hi i) ⊆ Icc (0:ℝ) 1 :=
    d.cover ▸ subset_iUnion (fun j : Fin m => Icc (d.lo j) (d.hi j)) i
  exact ⟨(inc ⟨le_rfl,h⟩).1,(inc ⟨h,le_rfl⟩).2⟩

/-- A finite closed cover cannot approach x strictly from the right using
only pieces which end at x. The chosen interval extends strictly beyond x. -/
theorem extends_right (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ i, d.lo i ≤ x ∧ x < d.hi i := by
  let J := fun i => Icc (d.lo i) (d.hi i) ∩ Ioc x 1
  have cov : Ioc x 1 ⊆ ⋃ i, J i := by
    intro y hy
    have h : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hy.1.le, hy.2⟩
    rw [← d.cover] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi,hy⟩
  have atx : x ∈ closure (Ioc x 1) := by rw [closure_Ioc hx'.ne]; exact ⟨le_rfl,hx'.le⟩
  have hu := closure_mono cov atx
  rw [closure_iUnion_of_finite] at hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  have hcl : closure (J i) ⊆ Icc (d.lo i) (d.hi i) :=
    closure_minimal inter_subset_left isClosed_Icc
  have hn : (J i).Nonempty := by
    by_contra empty
    have j0 : J i = ∅ := Set.not_nonempty_iff_eq_empty.mp (by exact empty)
    simpa [j0] using hi
  obtain ⟨y,hy,hy'⟩ := hn
  exact ⟨i,(hcl hi).1,hy'.1.trans_le hy.2⟩

theorem first : ∃ i, d.lo i = 0 ∧ d.lo i < d.hi i := by
  obtain ⟨i,lo,hi⟩ := d.extends_right 0 le_rfl (by norm_num)
  exact ⟨i,le_antisymm lo (d.bounds i (lo.trans hi.le)).1,lo.trans_lt hi⟩

theorem last : ∃ i, d.hi i = 1 ∧ d.lo i < d.hi i := by
  let J := fun i => Icc (d.lo i) (d.hi i) ∩ Ico (0:ℝ) 1
  have cov : Ico (0:ℝ) 1 ⊆ ⋃ i, J i := by
    intro y hy
    have h : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.le⟩
    rw [← d.cover] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi,hy⟩
  have at1 : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]; exact ⟨zero_le_one,le_rfl⟩
  have h := closure_mono cov at1
  rw [closure_iUnion_of_finite] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  have hcl : closure (J i) ⊆ Icc (d.lo i) (d.hi i) :=
    closure_minimal inter_subset_left isClosed_Icc
  have hn : (J i).Nonempty := by
    by_contra empty
    have j0 := Set.not_nonempty_iff_eq_empty.mp empty
    simpa [j0] using hi
  obtain ⟨y,hy,hy'⟩ := hn
  have hpos := hy.1.trans_lt (hy'.2.trans_le (hcl hi).2)
  exact ⟨i,le_antisymm (d.bounds i hpos.le).2 (hcl hi).2,hpos⟩

theorem successor (i : Fin m) (hp : d.lo i < d.hi i) (hr : d.hi i < 1) :
    ∃ j, d.lo j = d.hi i ∧ d.lo j < d.hi j ∧ i ≠ j := by
  obtain ⟨j,hl,hh⟩ := d.extends_right (d.hi i) ((d.bounds i hp.le).1.trans hp.le) hr
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ hh
  have eql : d.lo j = d.hi i := by
    apply le_antisymm hl
    by_contra! lt
    let x := max (d.lo i) (d.lo j)
    have hx : x < d.hi i := max_lt hp lt
    exact hx.ne (d.disjoint i j ne
      (show x ∈ Icc (d.lo i) (d.hi i) ∩ Icc (d.lo j) (d.hi j) from
        ⟨⟨le_max_left _ _,hx.le⟩,⟨le_max_right _ _,(hx.trans hh).le⟩⟩)
      ⟨⟨hp.le,le_rfl⟩,hl,hh.le⟩)
  exact ⟨j,eql,eql ▸ hh,ne⟩

/-- A marked endpoint on each nontrivial piece must occur at an endpoint of
the polygon side or be marked by both of the incident pieces. -/
theorem marked_endpoint (right : Fin m → Prop) :
    (∃ i, d.lo i < d.hi i ∧ d.lo i = 0 ∧ ¬ right i) ∨
    (∃ i, d.lo i < d.hi i ∧ d.hi i = 1 ∧ right i) ∨
    (∃ i j, d.lo i < d.hi i ∧ d.lo j < d.hi j ∧ i ≠ j ∧
      d.hi i = d.lo j ∧ right i ∧ ¬ right j) := by
  classical
  obtain ⟨i,h0,hi⟩ := d.first
  by_cases hr : right i
  · let s := Finset.univ.filter (fun k => d.lo k < d.hi k ∧ right k)
    have hs : s.Nonempty := ⟨i,by simp [s,hi,hr]⟩
    obtain ⟨k,hk,best⟩ := Finset.exists_max_image s d.hi hs
    obtain ⟨hpos,hdir⟩ : d.lo k < d.hi k ∧ right k := (Finset.mem_filter.mp hk).2
    rcases lt_or_eq_of_le (d.bounds k hpos.le).2 with hlt|hend
    · obtain ⟨j,hmeet,hj,hne⟩ := d.successor k hpos hlt
      right; right
      refine ⟨k,j,hpos,hj,hne,hmeet.symm,hdir,?_⟩
      intro rj
      have hh := best j (by simp [s,hj,rj])
      linarith
    · exact Or.inr (Or.inl ⟨k,hpos,hend,hdir⟩)
  · exact Or.inl ⟨i,hi,h0,hr⟩

end ChordPartition
end RegularPolygonTiling
