module

public import RegularPolygonTiling.RunEndpoint

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Fan Set

/-- A second support through a point in the relative interior of a
nontrivial side has the same level line as that side. -/
theorem support_line_unique (f g : Point →ₗ[ℝ] ℝ) (nf : f≠0) (ng : g≠0)
    (c b : ℝ) (u v x : Point) (uv : u≠v) (inside : x∈openSegment ℝ u v)
    (fu : f u=c) (fv : f v=c) (gu : g u ≤ b) (gv : g v ≤ b) (gx : g x=b) :
    {p | f p=c} = {p | g p=b} := by
  rw [openSegment_eq_image_lineMap] at inside
  obtain ⟨w,hw,eq⟩ := inside
  rw [← eq,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at gx
  have eu : g u=b := by
    apply le_antisymm gu; by_contra! lt
    nlinarith [mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr lt),mul_nonneg hw.1.le (sub_nonneg.mpr gv)]
  have ev : g v=b := by
    rw [eu] at gx
    have zero : w*(g v-b)=0 := by linarith only [gx]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hw.1.ne')
  obtain ⟨r,all⟩ := same_normal f g nf (u-v) (sub_ne_zero.mpr uv)
    (by rw [map_sub,fu,fv,sub_self]) (by rw [map_sub,eu,ev,sub_self])
  have rb : r*c=b := by rw [← fu,← all u,eu]
  have nr : r≠0 := by
    intro zero
    apply ng
    apply LinearMap.ext
    intro z
    change g z = 0
    simp [all z,zero]
  ext z
  change f z=c ↔ g z=b
  rw [all z,← rb]
  exact ⟨congrArg (r*·),mul_left_cancel₀ nr⟩

/-- Arclength equality locates a point uniquely on a fixed line. -/
theorem CutChart.inj_on_line {f : Point →ₗ[ℝ] ℝ} {c : ℝ} (F : CutChart f c)
    {x y : Point} (fx : f x=c) (fy : f y=c) (eq : F.axis x=F.axis y) : x=y := by
  by_contra no
  have pos := LocalAngles.pos_length no
  rw [F.metric _ _ fx fy,eq,sub_self,abs_zero] at pos; exact lt_irrefl _ pos

namespace EdgeIndex
variable {n : ℕ} {d : RealDissection n} {f : Point →ₗ[ℝ] ℝ} {c : ℝ}

theorem at_end (F : CutChart f c) (nf : f≠0) (i : EdgeIndex d f c) (z : ℝ)
    (endPt : (intervals F nf).lo i=z ∨ (intervals F nf).hi i=z) :
    ∃ x, f x=c ∧ F.axis x=z ∧ x∈(d.pieces i.val.1).vertices := by
  have ends : i.left∈(d.pieces i.val.1).vertices ∧ i.right∈(d.pieces i.val.1).vertices := by
    rcases i with ⟨⟨j,l⟩,h⟩; cases l <;> simp [left,right,fromEnd,toEnd,Triangle.vertices]
  change min (F.axis i.left) (F.axis i.right)=z ∨ max (F.axis i.left) (F.axis i.right)=z at endPt
  rcases le_total (F.axis i.left) (F.axis i.right) with le|ge
  · rw [min_eq_left le,max_eq_right le] at endPt
    exact endPt.elim (fun h => ⟨i.left,i.property.1,h,ends.1⟩)
      (fun h => ⟨i.right,i.property.2.1,h,ends.2⟩)
  · rw [min_eq_right ge,max_eq_left ge] at endPt
    exact endPt.elim (fun h => ⟨i.right,i.property.2.1,h,ends.2⟩)
      (fun h => ⟨i.left,i.property.1,h,ends.1⟩)

theorem flat_at (F : CutChart f c) (nf : f≠0) (i : EdgeIndex d f c) {x : Point} (fx : f x=c)
    (lo : (intervals F nf).lo i < F.axis x) (hi : F.axis x < (intervals F nf).hi i) :
    x∈openSegment ℝ i.left i.right ∧ i.val.1∈passingTiles d x := by
  classical
  have hit : F.axis x∈F.axis '' segment ℝ i.left i.right := by
    rw [projected]; exact ⟨lo.le,hi.le⟩
  obtain ⟨y,on,xy⟩ := hit
  obtain ⟨yt,fy⟩ := segment_on i on
  have same := F.inj_on_line fy fx xy
  subst y
  have diff₁ : i.left≠x := by
    rintro eq
    change min (F.axis i.left) (F.axis i.right) < F.axis x at lo
    change F.axis x < max (F.axis i.left) (F.axis i.right) at hi
    rw [eq] at lo hi; rcases le_total (F.axis x) (F.axis i.right) with l|l <;> simp [l] at lo hi
  have diff₂ : i.right≠x := by
    rintro eq
    change min (F.axis i.left) (F.axis i.right) < F.axis x at lo
    change F.axis x < max (F.axis i.left) (F.axis i.right) at hi
    rw [eq] at lo hi; rcases le_total (F.axis i.left) (F.axis x) with l|l <;> simp [l] at lo hi
  have nv : x∉(d.pieces i.val.1).vertices := by
    rcases i with ⟨⟨j,l⟩,bk⟩
    have avoid := line_not_all_vertices _ (nd d j) f nf c
    cases l <;> simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] <;>
      dsimp [left,right,fromEnd,toEnd] at diff₁ diff₂ <;>
      dsimp [BankSide,fromEnd,toEnd] at bk <;> grind
  exact ⟨mem_openSegment_of_ne_left_right diff₁ diff₂ on,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yt,nv⟩⟩

end EdgeIndex

/-- The physical terminal is a vertex of a tile on the transitioning bank.
It lies in the relative interior of a side of the unique passing tile on the
other bank. -/
theorem RunPhysical {n : ℕ} {d : RealDissection n} {f : Point →ₗ[ℝ] ℝ} (nf : f≠0) {c : ℝ}
    (F : CutChart f c) {s z : ℝ} (h : CutIntervals.RunEnd (EdgeIndex.intervals (d:=d) F nf)
      (EdgeIndex.intervals (d:=d) F.opposite (neg_ne_zero.mpr nf)) (fun k => k.val.2) s z) :
    ∃ x : Point, f x=c ∧ F.axis x=z ∧ (∃ k,x∈(d.pieces k).vertices) ∧
      ∃ j : EdgeIndex d (-f) (-c),x∈openSegment ℝ j.left j.right ∧ j.val.1∈passingTiles d x ∧
        ∀ k∈passingTiles d x,k=j.val.1 := by
  obtain ⟨i,iz,_⟩ := h.before
  obtain ⟨x,fx,xz,vertex⟩ := EdgeIndex.at_end F nf i z (Or.inr iz)
  obtain ⟨j,low,high⟩ := h.across
  rw [← xz] at low high
  obtain ⟨mid,pas⟩ := EdgeIndex.flat_at F.opposite (neg_ne_zero.mpr nf) j (congrArg Neg.neg fx) low high
  have v : ∃ k,x∈(d.pieces k).vertices := ⟨_,vertex⟩
  have uniq := Finset.card_le_one.mp (passing_tile_unique d x v)
  exact ⟨x,fx,xz,v,j,mid,pas,fun k hk => uniq k hk _ pas⟩

/-- All possible terminal certificates, independently of their original
choice of axis or bank, yield the same *physical line* at a given tile
vertex. -/
theorem terminal_line_unique {n : ℕ} {d : RealDissection n} {x : Point}
    (v : ∃ k,x∈(d.pieces k).vertices) {f g : Point →ₗ[ℝ] ℝ} (nf : f≠0) (ng : g≠0)
    {c b : ℝ} (i : EdgeIndex d f c) (j : EdgeIndex d g b)
    (inside : x∈openSegment ℝ i.left i.right) (fx : f x=c) (gx : g x=b)
    (ip : i.val.1∈passingTiles d x) (jp : j.val.1∈passingTiles d x) :
    {p | f p=c}={p | g p=b} := by
  have same := Finset.card_le_one.mp (passing_tile_unique d x v) i.val.1 ip j.val.1 jp
  have ends : i.left∈(d.pieces i.val.1).vertices ∧ i.right∈(d.pieces i.val.1).vertices := by
    rcases i with ⟨⟨k,l⟩,bk⟩; cases l <;> simp [EdgeIndex.left,EdgeIndex.right,fromEnd,toEnd,Triangle.vertices]
  have le (w : Point) (hw : w∈(d.pieces i.val.1).vertices) : g w ≤ b :=
    j.property.2.2 w (subset_convexHull ℝ _ (same ▸ hw))
  exact support_line_unique f g nf ng c b i.left i.right x i.distinct inside i.property.1 i.property.2.1
    (le _ ends.1) (le _ ends.2) gx

end RegularPolygonTiling.MismatchRouting
