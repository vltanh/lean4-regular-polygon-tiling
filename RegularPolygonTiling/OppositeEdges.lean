module

public import RegularPolygonTiling.RadialFans

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Set LocalAngles Fan

namespace MismatchRouting

/-- A second packed tile through an interior point of the first tile's
straight side lies on the opposite side of the supporting line. This also
applies when the point is a vertex of the second tile. -/
theorem opposite_support (s t : Triangle) (hs : s.nondegenerate) (ht : t.nondegenerate)
    (pack : Disjoint (interior s.region) (interior t.region)) (f : Point →ₗ[ℝ] ℝ) (nf : f≠0) (c : ℝ)
    (ss : ∀ y∈s.region, f y ≤ c) (u v x : Point) (uv : u≠v)
    (hu : u∈s.region) (hv : v∈s.region) (fu : f u=c) (fv : f v=c)
    (inside : x∈openSegment ℝ u v) (tx : x∈t.region) : ∀ z∈t.region,c ≤ f z := by
  have sc : Convex ℝ s.region := convex_convexHull _ _
  have tc : Convex ℝ t.region := convex_convexHull _ _
  have sx := sc.segment_subset hu hv (openSegment_subset_segment ℝ u v inside)
  obtain ⟨g,b,gs,gt⟩ := geometric_hahn_banach_open_open sc.interior isOpen_interior tc.interior isOpen_interior pack
  have gs' {y} (hy : y∈s.region) : g y ≤ b := by
    apply closure_minimal (fun w (hw : w∈interior s.region) => (gs w hw).le) (isClosed_Iic.preimage g.continuous)
    simpa [sc.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside s hs)] using subset_closure hy
  have gt' {y} (hy : y∈t.region) : b ≤ g y := by
    apply closure_minimal (fun w (hw : w∈interior t.region) => (gt w hw).le) (isClosed_Ici.preimage g.continuous)
    simpa [tc.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside t ht)] using subset_closure hy
  have gx := le_antisymm (gs' sx) (gt' tx)
  rw [openSegment_eq_image_lineMap] at inside
  obtain ⟨w,hw,e⟩ := inside
  rw [← e,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at gx
  have gu : g u=b := by
    apply le_antisymm (gs' hu)
    by_contra! lt
    nlinarith [mul_pos (sub_pos.mpr hw.2) (sub_pos.mpr lt),mul_nonneg hw.1.le (sub_nonneg.mpr (gs' hv))]
  have gv : g v=b := by
    rw [gu] at gx
    have id : w*(g v-b)=0 := by linarith only [gx]
    exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left hw.1.ne')
  obtain ⟨r,hr⟩ := same_normal f g.toLinearMap nf (u-v) (sub_ne_zero.mpr uv)
    (by rw [map_sub,fu,fv,sub_self]) (by change g (u-v)=0; rw [map_sub,gu,gv,sub_self])
  have rb : r*c=b := by rw [← fu,← hr u]; exact gu
  have rp : 0 < r := by
    by_contra! bad
    obtain ⟨w,wi⟩ := nonempty_inside s hs
    have lim := mul_le_mul_of_nonpos_left (ss w (interior_subset wi)) bad
    rw [rb,← hr w] at lim
    exact (gs w wi).not_ge lim
  intro z hz
  apply (mul_le_mul_iff_right₀ rp).mp
  rw [rb,← hr z]
  exact gt' hz

/-- A point on a supporting line which is not a tile vertex must be in the
relative interior of a whole side of that tile. -/
theorem face_through_nonvertex (t : Triangle) (ht : t.nondegenerate) (f : Point →ₗ[ℝ] ℝ)
    (nf : f≠0) (c : ℝ) (sup : ∀ x∈t.region,f x ≤ c) (x : Point) (tx : x∈t.region)
    (fx : f x=c) (nv : x∉t.vertices) :
    ∃ y z u, IsTileEdge t y z u ∧ x∈openSegment ℝ y z ∧ f y=c ∧ f z=c := by
  let F := t.region ∩ {y | f y=c}
  have xf : x∈F := ⟨tx,fx⟩
  have seg (y z u : Point) (edge : IsTileEdge t y z u) (eq : F=segment ℝ y z) :
      ∃ a b w, IsTileEdge t a b w ∧ x∈openSegment ℝ a b ∧ f a=c ∧ f b=c := by
    have ym : y∈t.vertices := by
      have h := (List.Perm.mem_iff edge).mp (show y∈[y,z,u] by simp)
      simpa [Triangle.vertices] using h
    have zm : z∈t.vertices := by
      have h := (List.Perm.mem_iff edge).mp (show z∈[y,z,u] by simp)
      simpa [Triangle.vertices] using h
    have yf : y∈F := by rw [eq]; exact left_mem_segment ℝ y z
    have zf : z∈F := by rw [eq]; exact right_mem_segment ℝ y z
    exact ⟨y,z,u,edge,mem_openSegment_of_ne_left_right (fun h => nv (h ▸ ym))
      (fun h => nv (h ▸ zm)) (eq ▸ xf),yf.2,zf.2⟩
  rcases triangle_face_cases t ht f nf c sup with one|e|e|e
  · let A := t.vertices ∩ {z | f z=c}
    have hull : F=convexHull ℝ A := hull_support_line _ f c (fun z hz => sup _ (subset_convexHull ℝ _ hz))
    have non : A.Nonempty := by
      by_contra no
      have em := Set.not_nonempty_iff_eq_empty.mp no
      rw [hull,em,convexHull_empty] at xf
      exact xf
    obtain ⟨y,hy⟩ := non
    have fy : y∈F := by rw [hull]; exact subset_convexHull ℝ A hy
    exact (nv ((one fy xf) ▸ hy.1)).elim
  · exact seg t.q t.r t.p ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)) e
  · exact seg t.r t.p t.q ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))) e
  · exact seg t.p t.q t.r (List.Perm.refl _) e

/-- Every nonvertex interior point of a tile side on a line meeting the
polygon on both sides lies inside a full side of another tile on the
opposite side. The resulting intervals give coverage on an internal cut. -/
theorem opposing_tile {n : ℕ} (d : RealDissection n) (i : Fin d.count)
    (f : Point →ₗ[ℝ] ℝ) (nf : f≠0) (c : ℝ) (sup : ∀ z∈(d.pieces i).region,f z ≤ c)
    (u v x : Point) (uv : u≠v) (hu : u∈(d.pieces i).region) (hv : v∈(d.pieces i).region)
    (fu : f u=c) (fv : f v=c) (xs : x∈openSegment ℝ u v)
    (across : ∃ w∈polygon n,c < f w) (nv : ∀ k, x∉(d.pieces k).vertices) :
    ∃ j : Fin d.count, j≠i ∧ (∀ z∈(d.pieces j).region,c ≤ f z) ∧
      ∃ a b w, IsTileEdge (d.pieces j) a b w ∧ x∈openSegment ℝ a b ∧ f a=c ∧ f b=c := by
  have nd (k : Fin d.count) : (d.pieces k).nondegenerate := by
    apply sub_ne_zero.mp
    change (d.pieces k).cross≠0
    intro zero
    have e := abs_cross_of_congruent (d.congruent k)
    rw [zero,abs_zero] at e
    exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp e.symm)
  have xi := (convex_convexHull ℝ (d.pieces i).vertices).segment_subset hu hv (openSegment_subset_segment ℝ u v xs)
  have xp : x∈polygon n := d.covers ▸ mem_iUnion.mpr ⟨i,xi⟩
  have fx : f x=c := by
    obtain ⟨a,_,r⟩ := (openSegment_eq_image_lineMap ℝ u v) ▸ xs
    rw [← r,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fu,fv]
    ring
  obtain ⟨w,wp,high⟩ := across
  have neq : w-x≠0 := by intro e; rw [sub_eq_zero.mp e,fx] at high; exact lt_irrefl _ high
  obtain ⟨l,len,lp,dif⟩ := LocalAngles.polar (w-x) neq
  have rwv : x+len • ray l=w := by rw [← dif]; abel
  have inc : (l : Direction)∈directions (polygon n) x := ⟨xp,len,lp,by change x+len • ray l∈_; rwa [rwv]⟩
  rw [directions_cover d.pieces d.covers] at inc
  obtain ⟨j,jx,r,rp,along⟩ := mem_iUnion.mp inc
  have sg : 0 < f (ray l) := by
    have ee := congrArg f rwv
    rw [map_add,map_smul,smul_eq_mul,fx] at ee
    exact (mul_pos_iff_of_pos_left lp).mp (by linarith)
  have ji : j≠i := by
    rintro rfl
    have le := sup _ along
    change f (x+r • ray l) ≤ c at le
    rw [map_add,map_smul,smul_eq_mul,fx] at le
    linarith [mul_pos rp sg]
  have lower := opposite_support _ _ (nd i) (nd j) (d.disjoint i j ji.symm) f nf c sup u v x uv hu hv fu fv xs jx
  obtain ⟨a,b,z,e,inside,fa,fb⟩ := face_through_nonvertex (d.pieces j) (nd j) (-f) (neg_ne_zero.mpr nf) (-c)
    (fun y hy => neg_le_neg (lower y hy)) x jx (congrArg Neg.neg fx) (nv j)
  exact ⟨j,ji,lower,a,b,z,e,inside,neg_injective fa,neg_injective fb⟩

end MismatchRouting
end RegularPolygonTiling
