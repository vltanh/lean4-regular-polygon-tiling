module

public import RegularPolygonTiling.OrderedCut

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Fan Set Label

/-- A linear arclength coordinate on a line. -/
structure CutChart (f : Point →ₗ[ℝ] ℝ) (c : ℝ) where
  axis : Point →ₗ[ℝ] ℝ
  metric : ∀ x y,f x=c → f y=c → sideLength x y=|axis x-axis y|

def lineNormal (θ : ℝ) := dot (-Real.sin θ,Real.cos θ)

theorem lineNormal_ne (θ : ℝ) : lineNormal θ≠0 := by
  intro e
  have zero := congrArg (fun f : Point →ₗ[ℝ] ℝ => f (-Real.sin θ,Real.cos θ)) e
  change -Real.sin θ * -Real.sin θ+Real.cos θ*Real.cos θ=0 at zero
  nlinarith [Real.sin_sq_add_cos_sq θ]

def polarChart (θ c : ℝ) : CutChart (lineNormal θ) c where
  axis := dot (ray θ)
  metric := by
    intro x y fx fy
    have gram : (dot (ray θ) x-dot (ray θ) y)^2+(lineNormal θ x-lineNormal θ y)^2=squaredDistance x y := by
      dsimp [ray,dot,lineNormal,squaredDistance]
      linear_combination ((x.1-y.1)^2+(x.2-y.2)^2)*(Real.sin_sq_add_cos_sq θ)
    rw [fx,fy,sub_self,zero_pow (by decide : 2≠0),add_zero] at gram
    unfold sideLength
    rw [← gram,Real.sqrt_sq_eq_abs]

def CutChart.opposite {f : Point →ₗ[ℝ] ℝ} {c : ℝ} (F : CutChart f c) : CutChart (-f) (-c) where
  axis := F.axis
  metric := fun x y hx hy => F.metric x y (neg_injective hx) (neg_injective hy)

abbrev EdgeIndex {n : ℕ} (d : RealDissection n) (f : Point →ₗ[ℝ] ℝ) (c : ℝ) :=
  {i : Fin d.count × Label // BankSide (d.pieces i.1) i.2 f c}

namespace EdgeIndex
variable {n : ℕ} {d : RealDissection n} {f : Point →ₗ[ℝ] ℝ} {c : ℝ}

def left (e : EdgeIndex d f c) := fromEnd (d.pieces e.val.1) e.val.2
def right (e : EdgeIndex d f c) := toEnd (d.pieces e.val.1) e.val.2

theorem nd (d : RealDissection n) (i : Fin d.count) : (d.pieces i).nondegenerate := by
  apply sub_ne_zero.mp
  change (d.pieces i).cross≠0
  intro zero
  have eq := abs_cross_of_congruent (d.congruent i)
  rw [zero,abs_zero] at eq
  exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp eq.symm)

theorem distinct (e : EdgeIndex d f c) : e.left≠e.right := by
  rcases e with ⟨⟨i,l⟩,bank⟩
  have ne := sub_ne_zero.mpr (nd d i)
  change (d.pieces i).cross≠0 at ne
  cases l <;> dsimp [left,right,fromEnd,toEnd] <;> intro same <;>
    unfold Triangle.cross at ne <;> rw [same] at ne <;> apply ne <;> ring

theorem tile_injective (nf : f≠0) :
    Function.Injective (fun e : EdgeIndex d f c => e.val.1) := by
  rintro ⟨⟨i,l⟩,hl⟩ ⟨⟨j,r⟩,hr⟩ eq
  change i=j at eq
  subst j
  have nl := line_not_all_vertices (d.pieces i) (nd d i) f nf c
  have left₁ := hl.1
  have left₂ := hl.2.1
  have right₁ := hr.1
  have right₂ := hr.2.1
  apply Subtype.ext
  cases l <;> cases r <;> dsimp [fromEnd,toEnd] at left₁ left₂ right₁ right₂ <;>
    first | rfl | exfalso; exact nl ⟨by assumption,by assumption,by assumption⟩

theorem side_length (e : EdgeIndex d f c) :
    sideLength e.left e.right=lengthOf (sideLength d.prototype.q d.prototype.r)
      (sideLength d.prototype.r d.prototype.p) (sideLength d.prototype.p d.prototype.q) e.val.2 := by
  rcases e with ⟨⟨i,l⟩,bank⟩
  obtain ⟨p,q,r⟩ := d.congruent i
  cases l
  · exact congrArg Real.sqrt p
  · exact congrArg Real.sqrt q
  · exact congrArg Real.sqrt r

def lo (F : CutChart f c) (e : EdgeIndex d f c) := min (F.axis e.left) (F.axis e.right)
def hi (F : CutChart f c) (e : EdgeIndex d f c) := max (F.axis e.left) (F.axis e.right)

theorem projected (F : CutChart f c) (e : EdgeIndex d f c) :
    F.axis '' segment ℝ e.left e.right = Icc (lo F e) (hi F e) := by
  change F.axis.toAffineMap '' segment ℝ e.left e.right = _
  rw [image_segment ℝ F.axis.toAffineMap]
  change segment ℝ (F.axis e.left) (F.axis e.right) = _
  rcases le_total (F.axis e.left) (F.axis e.right) with le|ge
  · simp only [lo,hi,min_eq_left le,max_eq_right le,segment_eq_Icc le]
  · rw [segment_symm,segment_eq_Icc ge]
    simp only [lo,hi,min_eq_right ge,max_eq_left ge]

theorem width (F : CutChart f c) (e : EdgeIndex d f c) :
    hi F e-lo F e=sideLength e.left e.right := by
  rw [F.metric e.left e.right e.property.1 e.property.2.1]
  rcases le_total (F.axis e.left) (F.axis e.right) with le|ge
  · rw [hi,lo,max_eq_right le,min_eq_left le,abs_of_nonpos (sub_nonpos.mpr le)]; ring
  · rw [hi,lo,max_eq_left ge,min_eq_right ge,abs_of_nonneg (sub_nonneg.mpr ge)]

theorem segment_on (e : EdgeIndex d f c) {x : Point} (hx : x∈segment ℝ e.left e.right) :
    x∈(d.pieces e.val.1).region ∧ f x=c := by
  have members : e.left∈(d.pieces e.val.1).vertices ∧ e.right∈(d.pieces e.val.1).vertices := by
    rcases e with ⟨⟨i,l⟩,bank⟩; cases l <;> simp [left,right,fromEnd,toEnd,Triangle.vertices]
  refine ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ members.1)
    (subset_convexHull ℝ _ members.2) hx,?_⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t,_,rfl⟩ := hx
  have fl : f e.left = c := e.property.1
  have fr : f e.right = c := e.property.2.1
  rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fl,fr]
  ring

def intervals (F : CutChart f c) (nf : f≠0) : CutIntervals (EdgeIndex d f c) where
  lo := lo F
  hi := hi F
  positive e := sub_pos.mp ((width F e).symm ▸ LocalAngles.pos_length e.distinct)
  ordered := by
    intro i j ne
    have separate := shared_face_subsingleton _ _ (nd d i.val.1) (nd d j.val.1)
      (d.disjoint _ _ (fun h => ne (tile_injective nf h))) f nf c i.property.2.2 j.property.2.2
    have matchPt {x y : Point} (fx : f x=c) (fy : f y=c) (same : F.axis x=F.axis y) : x=y := by
      by_contra no
      have pos := LocalAngles.pos_length no
      rw [F.metric _ _ fx fy,same,sub_self,abs_zero] at pos; exact lt_irrefl _ pos
    have overlap {u : ℝ} (ui : u∈Icc (lo F i) (hi F i)) (uj : u∈Icc (lo F j) (hi F j)) :
        ∃ x, x∈((d.pieces i.val.1).region ∩ (d.pieces j.val.1).region) ∩ {x | f x=c} ∧ F.axis x=u := by
      rw [← projected] at ui uj
      obtain ⟨x,ix,ex⟩ := ui
      obtain ⟨y,jy,ey⟩ := uj
      obtain ⟨xi,fx⟩ := segment_on i ix
      obtain ⟨yj,fy⟩ := segment_on j jy
      have xy := matchPt fx fy (ex.trans ey.symm)
      exact ⟨x,⟨⟨xi,by rwa [xy]⟩,fx⟩,ex⟩
    by_contra! between
    let l := max (lo F i) (lo F j)
    let h := min (hi F i) (hi F j)
    have il := sub_pos.mp ((width F i).symm ▸ LocalAngles.pos_length i.distinct)
    have jl := sub_pos.mp ((width F j).symm ▸ LocalAngles.pos_length j.distinct)
    have lt : l < h := by
      apply max_lt <;> apply lt_min <;> tauto
    have li : lo F i ≤ l := le_max_left _ _
    have lj : lo F j ≤ l := le_max_right _ _
    have ui : h ≤ hi F i := min_le_left _ _
    have uj : h ≤ hi F j := min_le_right _ _
    obtain ⟨x,xm,ex⟩ := overlap ⟨li,lt.le.trans ui⟩ ⟨lj,lt.le.trans uj⟩
    obtain ⟨y,ym,ey⟩ := overlap ⟨li.trans lt.le,ui⟩ ⟨lj.trans lt.le,uj⟩
    exact lt.ne (ex.symm.trans ((congrArg F.axis (separate xm ym)).trans ey))

theorem interval_support (F : CutChart f c) (nf : f≠0) :
    (intervals (d:=d) F nf).support=F.axis '' bank d.pieces f c := by
  ext x; constructor
  · intro hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    change x∈Icc (lo F e) (hi F e) at he
    rw [← projected] at he
    obtain ⟨p,seg,eq⟩ := he
    refine ⟨p,?_,eq⟩
    exact mem_iUnion.mpr ⟨e.val.1,mem_iUnion.mpr ⟨e.val.2,mem_iUnion.mpr ⟨e.property,seg⟩⟩⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hh⟩ := mem_iUnion.mp hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    obtain ⟨q,seg⟩ := mem_iUnion.mp hk
    let e : EdgeIndex d f c := ⟨(i,k),q⟩
    apply mem_iUnion.mpr; refine ⟨e,?_⟩
    change F.axis p∈Icc (lo F e) (hi F e)
    rw [← projected]; exact ⟨p,seg,rfl⟩

theorem interval_length (F : CutChart f c) (nf : f≠0) (e : EdgeIndex d f c) :
    (intervals F nf).hi e-(intervals F nf).lo e=lengthOf (sideLength d.prototype.q d.prototype.r)
      (sideLength d.prototype.r d.prototype.p) (sideLength d.prototype.p d.prototype.q) e.val.2 :=
  (width F e).trans e.side_length

end EdgeIndex

/-- At a simultaneous edge start the two banks of an actual cut have
ordered, consecutive tile-side chains with the appropriate prototype
lengths and equal total length. The finite words retain the tile indices. -/
theorem geometric_words {n : ℕ} (d : RealDissection n) (f : Point →ₗ[ℝ] ℝ) (nf : f≠0)
    (c : ℝ) (F : CutChart f c) (i : EdgeIndex d f c) (j : EdgeIndex d (-f) (-c))
    (above : ∃ w∈polygon n,c < f w) (below : ∃ w∈polygon n,f w < c)
    (start : (EdgeIndex.intervals F nf).lo i=(EdgeIndex.intervals F.opposite (neg_ne_zero.mpr nf)).lo j) :
    let I := EdgeIndex.intervals (d:=d) F nf
    let J := EdgeIndex.intervals (d:=d) F.opposite (neg_ne_zero.mpr nf)
    let len := wordLength (sideLength d.prototype.q d.prototype.r)
      (sideLength d.prototype.r d.prototype.p) (sideLength d.prototype.p d.prototype.q)
    ∃ e u v, I.Chain (I.lo i) e (i::u) ∧ J.Chain (J.lo j) e (j::v) ∧
      len ((i::u).map fun k => k.val.2)=len ((j::v).map fun k => k.val.2) := by
  classical
  letI : Fintype (EdgeIndex d f c) := Fintype.ofFinite _
  letI : Fintype (EdgeIndex d (-f) (-c)) := Fintype.ofFinite _
  apply CutIntervals.words_of_cut _ _ ?_ i j start _ _ _ _ _ (EdgeIndex.interval_length F nf)
    (EdgeIndex.interval_length F.opposite (neg_ne_zero.mpr nf))
  rw [EdgeIndex.interval_support,EdgeIndex.interval_support,banks_equal d f nf c above below]
  rfl

end RegularPolygonTiling.MismatchRouting
