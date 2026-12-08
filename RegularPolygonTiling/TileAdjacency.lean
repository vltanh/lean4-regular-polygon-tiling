module

public import RegularPolygonTiling.CutCoordinates
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
namespace ConjugateTiling
open Set MeasureTheory Fan MismatchRouting

/-- Adjacency uses a positive-length contact and permits T-junctions. -/
def Touch (s t : Triangle) : Prop := ¬(s.region ∩ t.region).Subsingleton

private theorem line_null (x v : Point) : volume (line[ℝ,x,v] : Set Point)=0 := by
  apply MeasureTheory.Measure.addHaar_affineSubspace
  intro top
  have f := (collinear_pair ℝ x v).finrank_le_one
  rw [← direction_affineSpan,top,AffineSubspace.direction_top] at f
  norm_num [Point,Module.finrank_prod] at f

private theorem interior_avoids (t : Triangle) (ht : t.nondegenerate) {E : Set Point}
    (null : volume E=0) : ∃ x∈interior t.region,x∉E := by
  by_contra! sub
  have h := measure_mono_null sub null
  exact (isOpen_interior.measure_pos volume (nonempty_inside t ht)).ne' h

/-- Every tile property which propagates across a nontrivial segment
propagates from a single tile to the entire dissection. -/
theorem propagate {n} (d : RealDissection n) (good : Fin d.count → Prop)
    (start : ∃ i,good i) (step : ∀ i j,good i → Touch (d.pieces i) (d.pieces j) → good j) :
    ∀ i,good i := by
  classical
  let G := ⋃ i : {i // good i},(d.pieces i.val).region
  let B := ⋃ j : {j // ¬good j},(d.pieces j.val).region
  have closed (i : Fin d.count) : IsClosed (d.pieces i).region := by
    exact (show (d.pieces i).vertices.Finite by simp [Triangle.vertices]).isClosed_convexHull ℝ
  have gcl : IsClosed G := isClosed_iUnion_of_finite (fun i => closed i.val)
  have bcl : IsClosed B := isClosed_iUnion_of_finite (fun i => closed i.val)
  have cov : polygon n⊆G∪B := by
    intro w hw
    rw [← d.covers] at hw
    obtain ⟨i,wi⟩ := mem_iUnion.mp hw
    by_cases gi : good i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,gi⟩,wi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,gi⟩,wi⟩)
  have fin : (G∩B).Finite := by
    have eq : G∩B=⋃ i : {i // good i},⋃ j : {j // ¬good j},
        (d.pieces i.val).region∩(d.pieces j.val).region := by
      ext
      simp [G,B]
    rw [eq]
    apply Set.finite_iUnion
    intro i; apply Set.finite_iUnion
    intro j
    apply Set.Subsingleton.finite
    by_contra distinct
    exact j.property (step i.val j.val i.property distinct)
  obtain ⟨i,gi⟩ := start
  obtain ⟨x,ix,nx⟩ := interior_avoids _ (EdgeIndex.nd d i) (fin.measure_zero volume)
  have gx : x∈G := mem_iUnion.mpr ⟨⟨i,gi⟩,interior_subset ix⟩
  intro j
  by_contra bj
  let lines := ⋃ v : ↥(G ∩ B : Set Point), (line[ℝ,x,v.val] : Set Point)
  letI := fin.fintype
  have null : volume lines=0 := measure_iUnion_null (fun v => line_null x v.val)
  obtain ⟨y,jy,ny⟩ := interior_avoids _ (EdgeIndex.nd d j) null
  have by' : y∈B := mem_iUnion.mpr ⟨⟨j,bj⟩,interior_subset jy⟩
  have ins (k : Fin d.count) : (d.pieces k).region⊆polygon n := by
    rw [← d.covers]
    exact subset_iUnion (fun j => (d.pieces j).region) k
  have sub := (convex_convexHull ℝ _).segment_subset (ins i (interior_subset ix)) (ins j (interior_subset jy))
  obtain ⟨v,vs,vb⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜:=ℝ) x y).isPreconnected G B
    gcl bcl (sub.trans cov) ⟨x,left_mem_segment ℝ _ _,gx⟩ ⟨y,right_mem_segment ℝ _ _,by'⟩
  have xv : x≠v := by rintro rfl; exact nx vb
  apply ny
  apply mem_iUnion.mpr
  refine ⟨⟨v,vb⟩,?_⟩
  rw [segment_eq_image_lineMap] at vs
  obtain ⟨s,_,rfl⟩ := vs
  have col := collinear_insert_of_mem_affineSpan_pair (AffineMap.lineMap_mem_affineSpan_pair s x y)
  exact col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) xv

/-- The supporting line of any positive-length contact carries a full edge
of each adjacent triangle. -/
theorem touching_edges {s t : Triangle} (sn : s.nondegenerate) (tn : t.nondegenerate)
    (dis : Disjoint (interior s.region) (interior t.region)) (touch : Touch s t) :
    ∃ f : Point →ₗ[ℝ] ℝ, f≠0 ∧ ∃ c : ℝ, (∃ x y z : Point,IsTileEdge s x y z ∧ f x=c ∧ f y=c) ∧
      (∃ x y z : Point,IsTileEdge t x y z ∧ f x=c ∧ f y=c) := by
  have cvs : Convex ℝ s.region := convex_convexHull _ _
  have cvt : Convex ℝ t.region := convex_convexHull _ _
  obtain ⟨f,c,fs,ft⟩ := geometric_hahn_banach_open_open cvs.interior isOpen_interior
    cvt.interior isOpen_interior dis
  have nf : f.toLinearMap≠0 := by
    intro eq
    obtain ⟨x,hx⟩ := nonempty_inside s sn
    obtain ⟨y,hy⟩ := nonempty_inside t tn
    have one := fs x hx
    have two := ft y hy
    change f.toLinearMap x < c at one
    change c < f.toLinearMap y at two
    rw [eq] at one two
    exact (lt_asymm one two)
  have hs (w) (hw : w∈s.region) : f w ≤ c := by
    apply closure_minimal (fun v hv => (fs v hv).le) (isClosed_Iic.preimage f.continuous)
    simpa [cvs.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside s sn)] using subset_closure hw
  have ht (w) (hw : w∈t.region) : c ≤ f w := by
    apply closure_minimal (fun v hv => (ft v hv).le) (isClosed_Ici.preimage f.continuous)
    simpa [cvt.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside t tn)] using subset_closure hw
  have get (p : Triangle) (pn : p.nondegenerate) (g : Point →ₗ[ℝ] ℝ) (ng : g≠0) (b : ℝ)
      (bound : ∀ w∈p.region,g w ≤ b) (inc : s.region∩t.region⊆p.region∩{w|g w=b}) :
      ∃ x y z : Point,IsTileEdge p x y z ∧ g x=b ∧ g y=b := by
    rcases triangle_face_cases p pn g ng b bound with bad|a|b'|c'
    · exact (touch (bad.anti inc)).elim
    · have lx := a.symm ▸ left_mem_segment ℝ p.q p.r
      have rx := a.symm ▸ right_mem_segment ℝ p.q p.r
      exact ⟨p.q,p.r,p.p,(List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _),lx.2,rx.2⟩
    · have lx := b'.symm ▸ left_mem_segment ℝ p.r p.p
      have rx := b'.symm ▸ right_mem_segment ℝ p.r p.p
      exact ⟨p.r,p.p,p.q,(List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)),lx.2,rx.2⟩
    · have lx := c'.symm ▸ left_mem_segment ℝ p.p p.q
      have rx := c'.symm ▸ right_mem_segment ℝ p.p p.q
      exact ⟨p.p,p.q,p.r,List.Perm.refl _,lx.2,rx.2⟩
  refine ⟨f.toLinearMap,nf,c,get s sn _ nf c hs (fun w hw => ⟨hw.1,le_antisymm (hs w hw.1) (ht w hw.2)⟩),?_⟩
  obtain ⟨x,y,z,eq,fx,fy⟩ := get t tn (-f.toLinearMap) (neg_ne_zero.mpr nf) (-c)
    (fun w hw => neg_le_neg (ht w hw))
    (fun w hw => ⟨hw.2,congrArg Neg.neg (le_antisymm (hs w hw.1) (ht w hw.2))⟩)
  exact ⟨x,y,z,eq,neg_injective fx,neg_injective fy⟩

end ConjugateTiling
end RegularPolygonTiling
