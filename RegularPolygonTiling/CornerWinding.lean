module

public import RegularPolygonTiling.CleanLabels

@[expose] public section
noncomputable section
open scoped Classical
namespace RegularPolygonTiling.CornerWinding
open Fan RadialFans

/-- Signed angle of an edge viewed from o, in units of π. The value on a
line through o is zero, including edges with endpoint o. -/
def increment (o a b : Point) : ℝ :=
  let k := det (a-o) (b-o)
  if 0 < k then angleAt o a b else if k < 0 then -(angleAt o a b) else 0

def orientation (t : Triangle) : ℝ := if 0 < t.cross then 1 else -1

def current (E : Point→Point→ℝ) (t : Triangle) : ℝ :=
  orientation t*(E t.p t.q+E t.q t.r+E t.r t.p)

theorem opposite (o a b : Point) : increment o b a= -(increment o a b) := by
  have neg : det (b-o) (a-o)= -det (a-o) (b-o) := by dsimp [det]; ring
  dsimp only [increment]
  rw [neg,angle_reverse o a b]
  split_ifs <;> grind

theorem vanishes (o a b : Point) (flat : det (a-o) (b-o)=0) : increment o a b=0 := by
  simp [increment,flat]

theorem bear_data (base : ℝ) (o a : Point) (inside : 0 < det (ray base) (a-o)) :
    ∃ θ : ℝ, base < θ ∧ θ < base+Real.pi ∧ ∃ r : ℝ, 0 < r ∧ a=o+r • ray θ := by
  have ne : a-o≠0 := by intro eq; rw [eq] at inside; simpa [det] using inside
  obtain ⟨θ,⟨lo,hi⟩,r,rp,eq⟩ := half_plane_direction base (a-o) ne inside.le
  have s : 0 < r*Real.sin (θ-base) := by
    have id : det (ray base) (a-o)=r*Real.sin (θ-base) := by
      rw [eq,← det_ray]; dsimp [det]; ring
    rwa [← id]
  have low : base < θ := lt_of_le_of_ne lo (by rintro rfl; simp at s)
  have high : θ < base+Real.pi := lt_of_le_of_ne hi (by intro h; rw [h] at s; simp at s)
  exact ⟨θ,low,high,r,rp,by rw [← eq]; abel⟩

def bearing (base : ℝ) (o a : Point) : ℝ :=
  if h : 0 < det (ray base) (a-o) then (bear_data base o a h).choose else 0

private theorem bearing_spec (base : ℝ) (o a : Point) (pos : 0 < det (ray base) (a-o)) :
    base < bearing base o a ∧ bearing base o a < base+Real.pi ∧
      ∃ r : ℝ,0 < r ∧ a=o+r • ray (bearing base o a) := by
  simpa only [bearing,dif_pos pos] using (bear_data base o a pos).choose_spec

theorem increment_rays (o : Point) (l h a b : ℝ) (ap : 0 < a) (bp : 0 < b)
    (near : -Real.pi < h-l ∧ h-l < Real.pi) :
    increment o (o+a • ray l) (o+b • ray h)=(h-l)/Real.pi := by
  have id : det ((o+a • ray l)-o) ((o+b • ray h)-o)=a*b*Real.sin (h-l) := by
    rw [add_sub_cancel_left,add_sub_cancel_left,← det_ray]; dsimp [det]; ring
  rcases lt_trichotomy l h with le|eq|ge
  · have sg := mul_pos (mul_pos ap bp) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr le) near.2)
    simp only [increment,id,if_pos sg]
    exact MismatchRouting.angle_of_rays o l h a b ap bp ⟨(sub_pos.mpr le).le,near.2.le⟩
  · subst h
    rw [vanishes _ _ _ (by rw [id,sub_self,Real.sin_zero,mul_zero]),sub_self,zero_div]
  · have sg := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ge) (by linarith [near.1] : l-h < Real.pi)
    have sr : Real.sin (h-l) < 0 := by rw [← neg_sub l h,Real.sin_neg]; linarith
    have neg := mul_neg_of_pos_of_neg (mul_pos ap bp) sr
    rw [increment,if_neg (by rw [id]; linarith),if_pos (by rwa [id]),
      angle_reverse o (o+b • ray h) (o+a • ray l),
      MismatchRouting.angle_of_rays o h l b a bp ap ⟨(sub_pos.mpr ge).le,by linarith [near.1]⟩]
    ring

/-- Within a single open half-plane the angle increment is an ordinary
potential difference, with no integer ambiguity from an argument branch. -/
theorem halfplane_increment (base : ℝ) (o a b : Point)
    (pa : 0 < det (ray base) (a-o)) (pb : 0 < det (ray base) (b-o)) :
    increment o a b=bearing base o b/Real.pi-bearing base o a/Real.pi := by
  obtain ⟨la,ha,r,rp,ea⟩ := bearing_spec base o a pa
  obtain ⟨lb,hb,t,tp,eb⟩ := bearing_spec base o b pb
  calc
    increment o a b=increment o (o+r • ray (bearing base o a)) (o+t • ray (bearing base o b)) :=
      congrArg₂ (increment o) ea eb
    _ = _ := by rw [increment_rays _ _ _ _ _ rp tp ⟨by linarith,by linarith⟩]; ring

theorem parallel_parallel {u v w : Point} (un : u≠0) (uv : det u v=0) (uw : det u w=0) :
    det v w=0 := by
  have a : u.1*det v w=0 := by dsimp [det] at *; linear_combination v.1*uw-w.1*uv
  have b : u.2*det v w=0 := by dsimp [det] at *; linear_combination v.2*uw-w.2*uv
  by_contra ne
  exact un (Prod.ext ((mul_eq_zero.mp a).resolve_right ne) ((mul_eq_zero.mp b).resolve_right ne))

/-- On every affine line, including a line through the observation point,
the edge increment telescopes for arbitrary subdivisions and orientations. -/
theorem line_potential (o a b : Point) (ne : a≠b) :
    ∃ F : Point→ℝ, ∀ u v, det (b-a) (u-a)=0 → det (b-a) (v-a)=0 →
      increment o u v=F v-F u := by
  let w := b-a
  have nz : w≠0 := sub_ne_zero.mpr ne.symm
  have same (u : Point) (hu : det w (u-a)=0) : det w (u-o)=det w (a-o) := by
    dsimp [det] at *; linear_combination hu
  by_cases zero : det w (a-o)=0
  · refine ⟨fun _ => 0,fun u v hu hv => ?_⟩
    rw [vanishes o u v (parallel_parallel nz ((same u hu).trans zero) ((same v hv).trans zero)),sub_zero]
  · obtain ⟨z,zn,good⟩ : ∃ z : Point, z≠0 ∧ ∀ u, det w (u-a)=0 → 0 < det z (u-o) := by
      rcases lt_or_gt_of_ne zero with lt|gt
      · refine ⟨-w,neg_ne_zero.mpr nz,fun u hu => ?_⟩
        have eq := same u hu
        dsimp [det] at *; nlinarith
      · exact ⟨w,nz,fun u hu => by rw [same u hu]; exact gt⟩
    obtain ⟨θ,r,rp,eq⟩ := LocalAngles.polar z zn
    have sign (u : Point) (hu : det w (u-a)=0) : 0 < det (ray θ) (u-o) := by
      have sg := good u hu
      have id : det z (u-o)=r*det (ray θ) (u-o) := by rw [eq]; dsimp [det]; ring
      rw [id] at sg
      exact (mul_pos_iff_of_pos_left rp).mp sg
    exact ⟨fun u => bearing θ o u/Real.pi,fun u v hu hv => halfplane_increment θ o u v (sign u hu) (sign v hv)⟩

private theorem triangle_positive (o a b c : Point) (positive : 0 < det (b-a) (c-a)) :
    0 ≤ increment o a b+increment o b c+increment o c a := by
  have outside (a b c : Point) (pos : 0 < det (b-a) (c-a)) (neg : det (a-o) (b-o) < 0) :
      increment o a b+increment o b c+increment o c a=0 := by
    have ne : b-a≠0 := by rintro eq; rw [eq] at pos; simp [det] at pos
    obtain ⟨θ,r,rp,eq⟩ := LocalAngles.polar (b-a) ne
    have axis (v : Point) : det (b-a) (v-o)=r*det (ray θ) (v-o) := by
      rw [eq]; dsimp [det]; ring
    have aa : 0 < det (b-a) (a-o) := by dsimp [det] at *; nlinarith
    have bb : 0 < det (b-a) (b-o) := by dsimp [det] at *; nlinarith
    have cc : 0 < det (b-a) (c-o) := by dsimp [det] at *; nlinarith
    rw [axis] at aa bb cc
    have A := (mul_pos_iff_of_pos_left rp).mp aa
    have B := (mul_pos_iff_of_pos_left rp).mp bb
    have C := (mul_pos_iff_of_pos_left rp).mp cc
    rw [halfplane_increment θ o a b A B,halfplane_increment θ o b c B C,halfplane_increment θ o c a C A]; ring
  by_cases one : det (a-o) (b-o) < 0
  · exact (outside a b c positive one).ge
  by_cases two : det (b-o) (c-o) < 0
  · have eq := outside b c a (by dsimp [det] at *; nlinarith) two
    linarith
  by_cases three : det (c-o) (a-o) < 0
  · have eq := outside c a b (by dsimp [det] at *; nlinarith) three
    linarith
  have nn (u v : Point) (h : ¬det (u-o) (v-o) < 0) : 0 ≤ increment o u v := by
    dsimp only [increment]
    split
    · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    · exact le_rfl
  linarith [nn a b one,nn b c two,nn c a three]

/-- Every oriented triangle contributes nonnegatively, including triangles
through the observation point along an edge or at a vertex. -/
theorem current_nonnegative (o : Point) (t : Triangle) (nd : t.nondegenerate) :
    0 ≤ current (increment o) t := by
  have ne : t.cross≠0 := sub_ne_zero.mpr nd
  by_cases h : 0 < t.cross
  · simpa [current,orientation,h] using triangle_positive o t.p t.q t.r h
  · have neg : t.cross < 0 := lt_of_le_of_ne (le_of_not_gt h) ne
    have rr : 0 < det (t.r-t.p) (t.q-t.p) := by
      dsimp [det,Triangle.cross] at neg ⊢
      nlinarith only [neg]
    have hi := triangle_positive o t.p t.r t.q rr
    rw [opposite o t.r t.p,opposite o t.q t.r,opposite o t.p t.q] at hi
    simp only [current,orientation,if_neg h,neg_one_mul]; linarith

theorem current_at_first (t : Triangle) (nd : t.nondegenerate) :
    current (increment t.p) t=angleAt t.p t.q t.r := by
  have zero1 : det (t.p-t.p) (t.q-t.p)=0 := by simp [det]
  have zero2 : det (t.r-t.p) (t.p-t.p)=0 := by simp [det]
  have nz : t.cross≠0 := sub_ne_zero.mpr nd
  rw [current,vanishes _ _ _ zero1,vanishes _ _ _ zero2,zero_add,add_zero]
  change (if 0 < t.cross then 1 else -1)*
      (if 0 < t.cross then _ else if t.cross < 0 then _ else _)=_
  by_cases pos : 0 < t.cross
  · simp [pos]
  · have neg : t.cross < 0 := lt_of_le_of_ne (le_of_not_gt pos) nz
    simp [pos,neg]

theorem current_at_second (t : Triangle) (nd : t.nondegenerate) :
    current (increment t.q) t=angleAt t.q t.r t.p := by
  let u : Triangle := ⟨t.q,t.r,t.p⟩
  have area : u.cross=t.cross := by dsimp [u,Triangle.cross]; ring
  have un : u.nondegenerate := sub_ne_zero.mp (show u.cross≠0 by rw [area]; exact sub_ne_zero.mpr nd)
  have e := current_at_first u un
  unfold current orientation at e ⊢
  rw [area] at e
  simpa only [u,add_comm,add_assoc,add_left_comm] using e

theorem current_at_third (t : Triangle) (nd : t.nondegenerate) :
    current (increment t.r) t=angleAt t.r t.p t.q := by
  let u : Triangle := ⟨t.r,t.p,t.q⟩
  have area : u.cross=t.cross := by dsimp [u,Triangle.cross]; ring
  have un : u.nondegenerate := sub_ne_zero.mp (show u.cross≠0 by rw [area]; exact sub_ne_zero.mpr nd)
  have e := current_at_first u un
  unfold current orientation at e ⊢
  rw [area] at e
  simpa only [u,add_comm,add_assoc,add_left_comm] using e

end RegularPolygonTiling.CornerWinding
