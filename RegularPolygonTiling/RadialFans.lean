module

public import RegularPolygonTiling.MismatchRouting

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Fan Set MeasureTheory LocalAngles
open scoped ENNReal

namespace RadialFans

/-- Choose the representing angle inside a specified *closed* half-turn,
including vectors parallel to either of its boundary rays. -/
theorem half_plane_direction (base : ℝ) (w : Point) (ne : w≠0)
    (side : 0 ≤ det (ray base) w) :
    ∃ v : ℝ, v∈Icc base (base+Real.pi) ∧ ∃ r : ℝ, 0 < r ∧ w=r • ray v := by
  obtain ⟨v,r,rp,eq⟩ := LocalAngles.polar w ne
  let a : Real.Angle := ((v-base : ℝ) : Real.Angle)
  have id : det (ray base) w=r*Real.sin (v-base) := by
    rw [eq,← det_ray]
    dsimp [det]; ring
  have sn : 0 ≤ Real.sin a.toReal := by
    rw [Real.Angle.sin_toReal]
    change 0 ≤ Real.sin (v-base)
    rw [id] at side
    exact nonneg_of_mul_nonneg_right side rp
  have lo : 0 ≤ a.toReal := by
    by_contra! neg
    have pos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr neg)
      (show -a.toReal < Real.pi by linarith [Real.Angle.neg_pi_lt_toReal a])
    rw [Real.sin_neg] at pos
    linarith
  have eqv : ((base+a.toReal : ℝ) : Real.Angle)=(v : Real.Angle) := by
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
    dsimp only [a]
    rw [Real.Angle.coe_sub]
    abel
  have rv : ray (base+a.toReal)=ray v := congrArg unitVector eqv
  exact ⟨base+a.toReal,⟨by linarith,by linarith [Real.Angle.toReal_le_pi a]⟩,r,rp,by rwa [rv]⟩

theorem edge_det {t : Triangle} {x y z : Point} (e : IsTileEdge t x y z)
    (ht : t.nondegenerate) : det (y-x) (z-x)≠0 := by
  have hd : det (t.q-t.p) (t.r-t.p)≠0 := sub_ne_zero.mpr ht
  rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals intro h; apply hd; dsimp [det] at h ⊢; first | linear_combination h | linear_combination -h

/-- Produce sorted angular endpoints for the edges of an actual triangle
at a vertex in a closed half-plane. This gives a sector of width in (0,π)
even when the triangle has a side on the dividing line. -/
theorem tile_sector {t : Triangle} (ht : t.nondegenerate) {x y z : Point}
    (edge : IsTileEdge t x y z) (base : ℝ)
    (sy : 0 ≤ det (ray base) (y-x)) (sz : 0 ≤ det (ray base) (z-x)) :
    ∃ l h : ℝ, base ≤ l ∧ l < h ∧ h ≤ base+Real.pi ∧ h-l < Real.pi ∧
      Nonempty (SectorAt t x l h) := by
  have hd := edge_det edge ht
  have ny : y-x≠0 := by intro zero; rw [zero] at hd; simp [det] at hd
  have nz : z-x≠0 := by intro zero; rw [zero] at hd; simp [det] at hd
  obtain ⟨l,lb,a,ap,ey⟩ := half_plane_direction base (y-x) ny sy
  obtain ⟨h,hb,b,bp,ez⟩ := half_plane_direction base (z-x) nz sz
  have dt : det (y-x) (z-x)=a*b*Real.sin (h-l) := by
    rw [ey,ez,← det_ray]; dsimp [det]; ring
  rw [dt] at hd
  have eyl : x+a • ray l=y := by rw [← ey]; abel
  have ezh : x+b • ray h=z := by rw [← ez]; abel
  have ne : l≠h := by rintro rfl; simp at hd
  have poslim : h-l≠Real.pi := by intro lim; rw [lim,Real.sin_pi,mul_zero] at hd; exact hd rfl
  have neglim : l-h≠Real.pi := by
    intro lim
    have eq : h-l = -Real.pi := by linarith
    rw [eq,Real.sin_neg,Real.sin_pi,neg_zero,mul_zero] at hd
    exact hd rfl
  rcases lt_or_gt_of_ne ne with lt|gt
  · refine ⟨l,h,lb.1,lt,hb.2,lt_of_le_of_ne (by linarith [hb.2,lb.1]) poslim,⟨⟨a,b,ap,bp,?_⟩⟩⟩
    rwa [eyl,ezh]
  · refine ⟨h,l,hb.1,gt,lb.2,lt_of_le_of_ne (by linarith [lb.2,hb.1]) neglim,⟨⟨b,a,bp,ap,?_⟩⟩⟩
    rw [eyl,ezh]
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans edge

/-- The outward polygon normal confines every incident triangle to the
closed half-turn at a point of its exposed side. -/
theorem on_polygon_side {n : ℕ} (d : RealDissection n) (hn : 3 ≤ n)
    (j : Fin n) (x : Point) (atSide : x∈segment ℝ (vertex n j.val) (vertex n (j.val+1)))
    (i : Fin d.count) (atTile : x∈(d.pieces i).vertices) :
    let base := start n j.val+halfStep n+Real.pi/2
    ∃ l h : ℝ, base ≤ l ∧ l < h ∧ h ≤ base+Real.pi ∧ h-l < Real.pi ∧ Nonempty (SectorAt (d.pieces i) x l h) := by
  let base := start n j.val+halfStep n+Real.pi/2
  let t := d.pieces i
  have ht : t.nondegenerate := by
    apply sub_ne_zero.mp
    intro e
    have h := abs_cross_of_congruent (d.congruent i)
    change t.cross=0 at e
    change |t.cross|=|d.prototype.cross| at h
    rw [e,abs_zero] at h
    exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp h.symm)
  have sub : t.region⊆polygon n := by
    rw [← d.covers]
    exact subset_iUnion (fun j => (d.pieces j).region) i
  have ex := polygonSide_exposed n hn j
  rw [← ex.2.2] at atSide
  have side (y : Point) (hy : y∈t.vertices) : 0 ≤ det (ray base) (y-x) := by
    have h := ex.2.1 y (sub (subset_convexHull ℝ t.vertices hy))
    let f := dot (normal n j.val)
    have eq : det (ray base) (y-x) = -(f (y-x)) := by
      dsimp [f,base,normal,det,dot,ray]
      rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]; ring
    rw [eq,map_sub,atSide.2]
    linarith
  have xy : ∃ y z, IsTileEdge t x y z ∧ y∈t.vertices ∧ z∈t.vertices := by
    change x∈t.vertices at atTile
    simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] at atTile
    rcases atTile with e|e|e
    · exact ⟨t.q,t.r,by rw [e]; exact List.Perm.refl _,by simp [Triangle.vertices],by simp [Triangle.vertices]⟩
    · refine ⟨t.r,t.p,?_,by simp [Triangle.vertices],by simp [Triangle.vertices]⟩
      rw [e]; exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    · refine ⟨t.p,t.q,?_,by simp [Triangle.vertices],by simp [Triangle.vertices]⟩
      rw [e]; exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  obtain ⟨y,z,e,hy,hz⟩ := xy
  exact tile_sector ht e base (side y hy) (side z hz)

/-- On common unwrapped angular coordinates, the corresponding intervals of
distinct tiles are ordered with disjoint interiors. -/
theorem sector_order {s t : Triangle} {o : Point} (hs : s.nondegenerate) (ht : t.nondegenerate)
    (pack : Disjoint (interior s.region) (interior t.region)) {a b c d : ℝ}
    (S : SectorAt s o a b) (T : SectorAt t o c d) (ab : a < b) (cd : c < d)
    (narrow : b-a < Real.pi) (other : d-c < Real.pi) : b ≤ c ∨ d ≤ a := by
  by_contra! cross
  let u := (max a c+min b d)/2
  have gap : max a c < min b d := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]; exact ⟨⟨ab,cross.2⟩,⟨cross.1,cd⟩⟩
  have au : a < u ∧ u < b := by dsimp [u]; constructor <;> linarith [le_max_left a c,min_le_left b d]
  have cu : c < u ∧ u < d := by dsimp [u]; constructor <;> linarith [le_max_right a c,min_le_right b d]
  have sm := edge_mem_vertices S.corners
  have tm := edge_mem_vertices T.corners
  exact boundary_sectors_disjoint _ _ hs ht pack o (sm _ (by simp)) (tm _ (by simp)) _ _ _ _
    ⟨_,S.ha,sm _ (by simp)⟩ ⟨_,S.hb,sm _ (by simp)⟩
    ⟨_,T.ha,tm _ (by simp)⟩ ⟨_,T.hb,tm _ (by simp)⟩ narrow other u au cu

/-- In a three-tile half-turn, the middle tile fills the angular interval
between the two boundary tiles. Hence each of its ends is exactly the ray
of the neighboring tile. -/
theorem three_fan {s t m : Triangle} {o : Point} (hs : s.nondegenerate)
    (hm : m.nondegenerate) (ht : t.nondegenerate)
    (sm : Disjoint (interior s.region) (interior m.region))
    (mt : Disjoint (interior m.region) (interior t.region))
    {a b c d e f : ℝ} (S : SectorAt s o a b) (M : SectorAt m o c d) (T : SectorAt t o e f)
    (order : a ≤ c ∧ e ≤ f ∧ d ≤ f) (pos : a < b ∧ c < d ∧ e < f)
    (narrow : b-a < Real.pi ∧ d-c < Real.pi ∧ f-e < Real.pi)
    (total : (b-a)+(d-c)+(f-e)=f-a) : b=c ∧ d=e := by
  have left := sector_order hs hm sm S M pos.1 pos.2.1 narrow.1 narrow.2.1
  have right := sector_order hm ht mt M T pos.2.1 pos.2.2 narrow.2.1 narrow.2.2
  rcases left with h|h <;> rcases right with k|k <;> constructor <;> linarith [order.1,order.2.2,pos.2.1,pos.2.2]

end RadialFans
end RegularPolygonTiling
