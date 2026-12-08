module

public import RegularPolygonTiling.AngularPacking

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Set Fan MeasureTheory
open scoped ENNReal

namespace LocalAngles

abbrev Direction := Real.Angle
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable instance : MeasureSpace Direction := by
  change MeasureSpace (AddCircle (2 * Real.pi))
  infer_instance

local instance : OpensMeasurableSpace Direction := by
  change OpensMeasurableSpace (AddCircle (2 * Real.pi))
  infer_instance

local instance : NullSingletonClass (volume : Measure Direction) := by
  change NullSingletonClass (volume : Measure (AddCircle (2 * Real.pi)))
  constructor
  intro v
  rw [AddCircle.add_projection_respects_measure (2 * Real.pi) 0 (measurableSet_singleton v)]
  apply measure_mono_null _ (measure_singleton ((AddCircle.equivIoc (2 * Real.pi) 0 v).val))
  intro x hx
  change x = _
  have eq : (x : AddCircle (2 * Real.pi)) = v := hx.1
  exact congrArg Subtype.val ((AddCircle.equivIoc_coe_eq hx.2).symm.trans (congrArg _ eq))

def unitVector (v : Direction) : Point := (Real.Angle.cos v, Real.Angle.sin v)

private theorem continuous_unitVector : Continuous unitVector :=
  Real.Angle.continuous_cos.prodMk Real.Angle.continuous_sin

@[simp] theorem unitVector_coe (t : ℝ) : unitVector (t : Direction) = ray t := rfl

/-- Directions along which a positive segment starts at x in a convex region.
At a T-junction the tile passing through x along a straight side contributes
its entire inward half-circle. -/
def directions (K : Set Point) (x : Point) : Set Direction :=
  {v | x ∈ K ∧ ∃ r : ℝ, 0 < r ∧ x+r • unitVector v ∈ K}

def angularMeasure (K : Set Point) (x : Point) : ℝ ≥ 0∞ := volume (directions K x)

theorem shrink (K : Set Point) (cv : Convex ℝ K) (x w : Point)
    (hx : x ∈ K) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (he : x+r • w ∈ K) : x+s • w ∈ K := by
  have hs' : s/r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs hr.le,(div_le_one hr).2 hsr⟩
  have z := cv.segment_subset hx he (lineMap_mem_segment ℝ x (x+r • w) hs')
  rw [AffineMap.lineMap_apply_module',add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne',add_comm] at z
  exact z

theorem measurable_directions (K : Set Point) (hcl : IsClosed K) (cv : Convex ℝ K) (x : Point) :
    MeasurableSet (directions K x) := by
  by_cases hx : x ∈ K
  · have eq : directions K x =
        ⋃ n : ℕ, (fun v : Direction => x + (1 / ((n:ℝ)+1)) • unitVector v) ⁻¹' K := by
      ext v
      constructor
      · rintro ⟨_,r,hr,he⟩
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
        exact mem_iUnion.mpr ⟨n,shrink K cv x _ hx hr (by positivity) hn.le he⟩
      · intro h
        obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact ⟨hx,_,by positivity,hn⟩
    rw [eq]
    apply MeasurableSet.iUnion
    intro n
    apply IsClosed.measurableSet
    apply hcl.preimage
    exact continuous_const.add (continuous_unitVector.const_smul (1 / ((n : ℝ) + 1)))
  · have e : directions K x = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hx h.1)
    rw [e]; exact MeasurableSet.empty

private theorem unit_det (u v : Direction) :
    det (unitVector u) (unitVector v) = Real.Angle.sin (v-u) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℝ, (a : Real.Angle) = u := ⟨Real.Angle.toReal u,Real.Angle.coe_toReal u⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℝ, (b : Real.Angle) = v := ⟨Real.Angle.toReal v,Real.Angle.coe_toReal v⟩
  rw [← Real.Angle.coe_sub]
  exact det_ray a b

/-- A nonzero Cartesian linear form vanishes on at most two unit directions. -/
private theorem finite_kernel_directions (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    {u : Direction | f (unitVector u) = 0}.Finite := by
  let S := {u : Direction | f (unitVector u) = 0}
  rcases S.eq_empty_or_nonempty with he|⟨u,hu⟩
  · rw [show {u : Direction | f (unitVector u)=0} = ∅ from he]; exact finite_empty
  · apply (show ({u,u+(Real.pi:Real.Angle)} : Set Direction).Finite by simp).subset
    intro v hv
    change f (unitVector u)=0 at hu
    change f (unitVector v)=0 at hv
    have e : det (unitVector u) (unitVector v) = 0 := by
      by_contra h
      rw [lin_expand f] at hu hv
      apply hf
      apply lin_zero
      · apply (mul_eq_zero.mp (show det (unitVector u) (unitVector v)*f (1,0)=0 by
          unfold det; linear_combination (unitVector v).2*hu - (unitVector u).2*hv)).resolve_left h
      · apply (mul_eq_zero.mp (show det (unitVector u) (unitVector v)*f (0,1)=0 by
          unfold det; linear_combination (unitVector u).1*hv - (unitVector v).1*hu)).resolve_left h
    rw [unit_det,Real.Angle.sin_eq_zero_iff] at e
    rcases e with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    · right; exact mem_singleton_iff.mpr (by rw [sub_eq_iff_eq_add] at e; simpa [add_comm] using e)

private theorem triangle_closed (t : Triangle) : IsClosed t.region :=
  (show ({t.p,t.q,t.r} : Set Point).Finite by simp).isClosed_convexHull ℝ

private theorem directions_inter_null (s t : Triangle) (hs : s.nondegenerate) (ht : t.nondegenerate)
    (pack : Disjoint (interior s.region) (interior t.region)) (x : Point) :
    volume (directions s.region x ∩ directions t.region x) = 0 := by
  rcases (directions s.region x ∩ directions t.region x).eq_empty_or_nonempty with he|⟨u,hsu,htu⟩
  · rw [he,measure_empty]
  have cv₁ : Convex ℝ s.region := convex_convexHull _ _
  have cv₂ : Convex ℝ t.region := convex_convexHull _ _
  obtain ⟨f,b,fs,ft⟩ := geometric_hahn_banach_open_open cv₁.interior isOpen_interior
    cv₂.interior isOpen_interior pack
  have ssub : s.region ⊆ {y | f y ≤ b} := by
    intro y hy
    apply closure_minimal (fun y (h : y ∈ interior s.region) => (fs y h).le) (isClosed_Iic.preimage f.continuous)
    simpa [cv₁.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside s hs)] using subset_closure hy
  have tsub : t.region ⊆ {y | b ≤ f y} := by
    intro y hy
    apply closure_minimal (fun y (h : y ∈ interior t.region) => (ft y h).le) (isClosed_Ici.preimage f.continuous)
    simpa [cv₂.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside t ht)] using subset_closure hy
  have fx : f x = b := le_antisymm (ssub hsu.1) (tsub htu.1)
  have ne : f.toLinearMap ≠ 0 := by
    intro ef
    obtain ⟨y,hy⟩ := nonempty_inside s hs
    have ez (y : Point) : f y = 0 := congrArg (fun g : Point →ₗ[ℝ] ℝ => g y) ef
    have h := fs y hy
    rw [ez y,← fx,ez x] at h
    exact lt_irrefl _ h
  apply measure_mono_null _ ((finite_kernel_directions f.toLinearMap ne).measure_zero volume)
  rintro v ⟨⟨_,a,ap,aa⟩,_,c,cp,cc⟩
  have hl : f (x+a • unitVector v) ≤ b := ssub aa
  have hr : b ≤ f (x+c • unitVector v) := tsub cc
  rw [map_add,map_smul,smul_eq_mul,fx] at hl hr
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith : a*f (unitVector v) ≤ 0) ap)
    (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c*f (unitVector v)) cp)

/-- Every direction entering the polygon at a point enters an incident
tile there. Finiteness and closedness retain the tile at the base point. -/
theorem directions_cover {m n : ℕ} (p : Fin m → Triangle)
    (cover : (⋃ i, (p i).region) = polygon n) (x : Point) :
    directions (polygon n) x = ⋃ i, directions (p i).region x := by
  ext v
  constructor
  · rintro ⟨hx,r,hr,he⟩
    let path := fun s : ℝ => x+s • unitVector v
    let I := fun i : Fin m => path ⁻¹' (p i).region ∩ Ioc (0:ℝ) r
    have sub : Ioc (0:ℝ) r ⊆ ⋃ i, I i := by
      intro s hs
      have h := shrink _ (show Convex ℝ (polygon n) from convex_convexHull _ _)
        _ _ hx hr hs.1.le hs.2 he
      rw [← cover] at h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i,hi,hs⟩
    have zero : (0:ℝ) ∈ closure (Ioc (0:ℝ) r) := by rw [closure_Ioc hr.ne]; exact ⟨le_rfl,hr.le⟩
    have hz := closure_mono sub zero
    rw [closure_iUnion_of_finite] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have cl : IsClosed (path ⁻¹' (p i).region) := (triangle_closed _).preimage (by dsimp [path]; fun_prop)
    have hx' := (closure_minimal (inter_subset_left : I i ⊆ path ⁻¹' (p i).region) cl) hi
    have non : (I i).Nonempty := by
      by_contra hh
      have empty := Set.not_nonempty_iff_eq_empty.mp hh
      simpa [empty] using hi
    obtain ⟨s,hs,hs'⟩ := non
    exact mem_iUnion.mpr ⟨i,by simpa [path] using hx',s,hs'.1,hs⟩
  · intro h
    obtain ⟨i,hx,r,hr,he⟩ := mem_iUnion.mp h
    have inside : (p i).region ⊆ polygon n := by
      rw [← cover]
      exact subset_iUnion (fun j => (p j).region) i
    exact ⟨inside hx,r,hr,inside he⟩

/-- Finite additivity of the local angle measure at every point of an actual
tiling. The statement includes points lying on a tile edge or polygon side. -/
theorem tiling_angular_measure {m n : ℕ} (p : Fin m → Triangle)
    (nd : ∀ i, (p i).nondegenerate)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (p i).region) (interior (p j).region))
    (cover : (⋃ i, (p i).region) = polygon n) (x : Point) :
    angularMeasure (polygon n) x = ∑ i, angularMeasure (p i).region x := by
  have cov := directions_cover p cover x
  unfold angularMeasure
  rw [cov,measure_iUnion₀ (fun i j h => directions_inter_null (p i) (p j) (nd i) (nd j) (pack i j h) x)
    (fun i => (measurable_directions _ (triangle_closed _) (convex_convexHull _ _) x).nullMeasurableSet),
    tsum_fintype]

theorem angularMeasure_of_notMem {K : Set Point} {x : Point} (h : x ∉ K) :
    angularMeasure K x = 0 := by
  have eq : directions K x = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hv => h hv.1)
  rw [angularMeasure,eq,measure_empty]

/-- A point in the interior sees the full circle of directions. -/
theorem angularMeasure_interior {K : Set Point} {x : Point} (h : x ∈ interior K) :
    angularMeasure K x = ENNReal.ofReal (2*Real.pi) := by
  have eq : directions K x = univ := eq_univ_iff_forall.mpr (by
    intro v
    let path := fun s : ℝ => x+s • unitVector v
    have cont : Continuous path := by dsimp [path]; fun_prop
    have hz : (0:ℝ) ∈ path ⁻¹' interior K := by simpa [path] using h
    obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_interior.preimage cont).mem_nhds hz)
    have hm : ε/2 ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith
    exact ⟨interior_subset h,ε/2,by positivity,interior_subset (sub hm)⟩)
  rw [angularMeasure,eq]
  exact AddCircle.measure_univ (2 * Real.pi)


/-- Every ray strictly between two incident rays making an angle less than
π occurs in the convex set. The radial distance is allowed to depend on the
direction. -/
theorem between_rays (K : Set Point) (cv : Convex ℝ K) (o : Point)
    (l u h : ℝ) (lu : l < u) (uh : u < h) (width : h-l < Real.pi)
    (hl : (l : Direction) ∈ directions K o) (hh : (h : Direction) ∈ directions K o) :
    (u : Direction) ∈ directions K o := by
  obtain ⟨ho,a,ap,ha⟩ := hl
  obtain ⟨_,b,bp,hb⟩ := hh
  let A := Real.sin (h-u)/a
  let B := Real.sin (u-l)/b
  have hp : 0 < A := div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) ap
  have hq : 0 < B := div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) bp
  have ab : 0 < A+B := add_pos hp hq
  have sh : 0 < Real.sin (h-l) := Real.sin_pos_of_pos_of_lt_pi (by linarith) width
  have add : A/(A+B)+B/(A+B)=1 := by rw [← add_div,div_self ab.ne']
  have combo := cv ha hb (div_nonneg hp.le ab.le) (div_nonneg hq.le ab.le) add
  refine ⟨ho,Real.sin (h-l)/(A+B),div_pos sh ab,?_⟩
  have eq : (A/(A+B)) • (o+a • ray l)+(B/(A+B)) • (o+b • ray h) =
      o + (Real.sin (h-l)/(A+B)) • ray u := by
    have split : Real.sin (h-l) • ray u =
        Real.sin (h-u) • ray l + Real.sin (u-l) • ray h := by
      apply Prod.ext <;> dsimp [ray] <;> simp only [Real.sin_sub] <;> ring
    have ha' : A*a = Real.sin (h-u) := div_mul_cancel₀ _ ap.ne'
    have hb' : B*b = Real.sin (u-l) := div_mul_cancel₀ _ bp.ne'
    apply Prod.ext
    · have v := congrArg Prod.fst split
      change Real.sin (h-l)*(ray u).1 = Real.sin (h-u)*(ray l).1+Real.sin (u-l)*(ray h).1 at v
      change A/(A+B)*(o.1+a*(ray l).1)+B/(A+B)*(o.1+b*(ray h).1) =
        o.1 + (Real.sin (h-l)/(A+B)) * (ray u).1
      field_simp [ab.ne']
      linear_combination -v + (ray l).1*ha' + (ray h).1*hb'
    · have v := congrArg Prod.snd split
      change Real.sin (h-l)*(ray u).2 = Real.sin (h-u)*(ray l).2+Real.sin (u-l)*(ray h).2 at v
      change A/(A+B)*(o.2+a*(ray l).2)+B/(A+B)*(o.2+b*(ray h).2) =
        o.2 + (Real.sin (h-l)/(A+B)) * (ray u).2
      field_simp [ab.ne']
      linear_combination -v + (ray l).2*ha' + (ray h).2*hb'
  exact eq ▸ combo

/-- A convex angle bounded by two support rays has angular measure h−l.
For the straight-angle case, an interior ray certifies which half-plane is
occupied. The direction statement is insensitive to the branch cut. -/
theorem angularMeasure_wedge (K : Set Point) (cl : IsClosed K) (cv : Convex ℝ K)
    (o : Point) (l q h : ℝ) (lq : l < q) (qh : q < h) (width : h-l ≤ Real.pi)
    (left : (l : Direction) ∈ directions K o) (mid : (q : Direction) ∈ directions K o)
    (right : (h : Direction) ∈ directions K o)
    (support : ∀ x ∈ K, 0 ≤ det (ray l) (x-o) ∧ 0 ≤ det (x-o) (ray h)) :
    angularMeasure K o = ENNReal.ofReal (h-l) := by
  let D := directions K o
  let V := ((↑) : ℝ → Direction) ⁻¹' D ∩ Ioc l (l+2*Real.pi)
  have proj : angularMeasure K o = volume V :=
    AddCircle.add_projection_respects_measure (2*Real.pi) l (measurable_directions K cl cv o)
  have low : Ioo l h ⊆ V := by
    intro u hu
    refine ⟨?_,hu.1,by linarith [hu.2,Real.pi_pos]⟩
    rcases lt_trichotomy u q with e|rfl|e
    · exact between_rays K cv o l _ q hu.1 e (by linarith) left mid
    · exact mid
    · exact between_rays K cv o q _ h e hu.2 (by linarith) mid right
  have up : V ⊆ Icc l h ∪ {l+2*Real.pi} := by
    rintro u ⟨⟨_,r,rp,hr⟩,ul,ub⟩
    by_cases he : u=l+2*Real.pi
    · exact Or.inr he
    left
    refine ⟨ul.le,?_⟩
    by_contra! beyond
    have limits := support _ hr
    change 0 ≤ det (ray l) ((o+r • ray u)-o) ∧ 0 ≤ det ((o+r • ray u)-o) (ray h) at limits
    have eq₁ : det (ray l) ((o+r • ray u)-o) = r*det (ray l) (ray u) := by dsimp [det]; ring
    have eq₂ : det ((o+r • ray u)-o) (ray h) = r*det (ray u) (ray h) := by dsimp [det]; ring
    simp only [eq₁,eq₂,det_ray] at limits
    have sl := nonneg_of_mul_nonneg_right limits.1 rp
    have sr := nonneg_of_mul_nonneg_right limits.2 rp
    rcases le_or_gt u (l+Real.pi) with hu|hu
    · have pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u-h) (by linarith : u-h < Real.pi)
      rw [← neg_sub u h,Real.sin_neg] at sr
      linarith
    · have pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < u-l-Real.pi)
        (by linarith [lt_of_le_of_ne ub he] : u-l-Real.pi < Real.pi)
      have eq : Real.sin (u-l) = -Real.sin (u-l-Real.pi) := by
        rw [← Real.sin_add_pi (u-l-Real.pi)]; congr 1 <;> ring
      linarith [eq]
  rw [proj]
  apply le_antisymm
  · calc
      _ ≤ volume (Icc l h ∪ {l+2*Real.pi}) := measure_mono up
      _ ≤ volume (Icc l h)+volume {l+2*Real.pi} := measure_union_le (μ := (volume : Measure ℝ)) _ _
      _ = _ := by rw [measure_singleton,add_zero,Real.volume_Icc]
  · simpa [Real.volume_Ioo] using measure_mono (μ := (volume : Measure ℝ)) low

/-- Evaluate the angle of a single triangle from its two ordered incident
rays. -/
theorem angularMeasure_sector {t : Triangle} {o : Point} {l h : ℝ}
    (sector : SectorAt t o l h) (lh : l < h) (hw : h-l < Real.pi) :
    angularMeasure t.region o = ENNReal.ofReal (h-l) := by
  obtain ⟨a,b,ap,bp,perm⟩ := sector
  have mem := edge_mem_vertices perm
  have cv : Convex ℝ t.region := convex_convexHull _ _
  have left : (l : Direction) ∈ directions t.region o := ⟨mem _ (by simp),a,ap,mem _ (by simp)⟩
  have right : (h : Direction) ∈ directions t.region o := ⟨mem _ (by simp),b,bp,mem _ (by simp)⟩
  let q := (l+h)/2
  have lq : l < q := by dsimp [q]; linarith
  have qh : q < h := by dsimp [q]; linarith
  apply angularMeasure_wedge _ (triangle_closed _) cv o l q h lq qh hw.le left
    (between_rays _ cv o l q h lq qh hw left right) right
  let P := {x : Point | 0 ≤ det (ray l) (x-o) ∧ 0 ≤ det (x-o) (ray h)}
  have verts : {t.p,t.q,t.r} = ({o,o+a • ray l,o+b • ray h} : Set Point) := by
    ext x; simpa using (List.Perm.mem_iff (a := x) perm).symm
  have side (x : Point) (d : ℝ) (v : Point) : det x ((o+d • v)-o) = d*det x v ∧
      det ((o+d • v)-o) x = d*det v x := by constructor <;> dsimp [det] <;> ring
  have hv : 0 ≤ Real.sin (h-l) := (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr lh) hw).le
  change convexHull ℝ ({t.p,t.q,t.r} : Set Point) ⊆ P
  apply convexHull_min
  · rw [verts]
    rintro v (rfl|rfl|hh)
    · simp [P,det]
    · change 0 ≤ det (ray l) ((o+a • ray l)-o) ∧ 0 ≤ det ((o+a • ray l)-o) (ray h)
      rw [(side _ _ _).1,(side _ _ _).2,det_ray,det_ray,sub_self,Real.sin_zero,mul_zero]
      exact ⟨le_rfl,mul_nonneg ap.le hv⟩
    · have := Set.mem_singleton_iff.mp hh
      subst v
      change 0 ≤ det (ray l) ((o+b • ray h)-o) ∧ 0 ≤ det ((o+b • ray h)-o) (ray h)
      rw [(side _ _ _).1,(side _ _ _).2,det_ray,det_ray,sub_self,Real.sin_zero,mul_zero]
      exact ⟨mul_nonneg bp.le hv,le_rfl⟩
  · intro x hx y hy c d hc hd sum
    have aff (w : Point) : det w (c • x+d • y-o) = c*det w (x-o)+d*det w (y-o) ∧
        det (c • x+d • y-o) w = c*det (x-o) w+d*det (y-o) w := by
      constructor <;> dsimp [det] <;>
        first | linear_combination (w.2*o.1-w.1*o.2)*(sub_eq_zero.mpr sum)
              | linear_combination (w.1*o.2-w.2*o.1)*(sub_eq_zero.mpr sum)
    change 0 ≤ det (ray l) (c • x+d • y-o) ∧ 0 ≤ det (c • x+d • y-o) (ray h)
    rw [(aff _).1,(aff _).2]
    exact ⟨add_nonneg (mul_nonneg hc hx.1) (mul_nonneg hd hy.1),
      add_nonneg (mul_nonneg hc hx.2) (mul_nonneg hd hy.2)⟩


theorem polar (w : Point) (hw : w ≠ 0) :
    ∃ l a : ℝ, 0 < a ∧ w = a • ray l := by
  let z : ℂ := ⟨w.1,w.2⟩
  have ne : z≠0 := fun h => hw (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  refine ⟨z.arg,‖z‖,norm_pos_iff.mpr ne,?_⟩
  exact Prod.ext (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm

theorem pos_length {x y : Point} (h : x≠y) : 0 < sideLength x y := by
  apply Real.sqrt_pos.mpr
  unfold squaredDistance
  by_contra! k
  have a : (x.1-y.1)^2=0 := by nlinarith [sq_nonneg (x.2-y.2),sq_nonneg (x.1-y.1)]
  have b : (x.2-y.2)^2=0 := by nlinarith [sq_nonneg (x.2-y.2),sq_nonneg (x.1-y.1)]
  exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp a)) (sub_eq_zero.mp (sq_eq_zero_iff.mp b)))

/-- For every nondegenerate Cartesian triangle the angular measure at its
first vertex is exactly π times its normalized coordinate angle. -/
theorem angularMeasure_at_vertex (t : Triangle) (ht : t.nondegenerate) :
    angularMeasure t.region t.p = ENNReal.ofReal (Real.pi * angleAt t.p t.q t.r) := by
  let x := t.p
  let y := t.q
  let z := t.r
  let θ := angleAt x y z
  have d : det (y-x) (z-x) ≠ 0 := sub_ne_zero.mpr ht
  have ne₁ : y≠x := by intro e; rw [e,sub_self] at d; simpa [det] using d
  have ne₂ : z≠x := by intro e; rw [e,sub_self] at d; simpa [det] using d
  have ne₃ : y≠z := by intro e; apply d; rw [e]; unfold det; ring
  have spec := (t.sineScale_spec ht)
  have sn : 0 < Real.sin (Real.pi*θ) :=
    (mul_pos_iff_of_pos_left spec.1).mp (by
      change 0 < t.sineScale*Real.sin (Real.pi*angleAt t.p t.q t.r)
      rw [spec.2.1]; exact pos_length ne₃)
  have bounds : 0 < θ ∧ θ < 1 := by
    have lo : 0 ≤ θ := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have hi : θ ≤ 1 := (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
    refine ⟨lt_of_le_of_ne lo (fun e => ?_),lt_of_le_of_ne hi (fun e => ?_)⟩
    · rw [← e,mul_zero,Real.sin_zero] at sn; exact lt_irrefl _ sn
    · rw [e,mul_one,Real.sin_pi] at sn; exact lt_irrefl _ sn
  obtain ⟨l,a,ap,ya⟩ := polar (y-x) (sub_ne_zero.mpr ne₁)
  have dt : det (y-x) (z-x) = a*det (ray l) (z-x) := by rw [ya]; dsimp [det]; ring
  have q : 0 < Real.pi*θ := mul_pos Real.pi_pos bounds.1
  have q' : Real.pi*θ < Real.pi := by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr bounds.2)]
  have xy : x+a • ray l = y := by rw [← ya]; abel
  rcases lt_or_gt_of_ne d with neg|pos
  · have hs : 0 ≤ (-1)*det (ray l) (z-x) := by
      rw [dt] at neg
      have hn := nonpos_of_mul_nonpos_right neg.le ap
      linarith
    obtain ⟨b,bp,zb⟩ := apex_direction x y z l a (-1) ap (Or.inr rfl) ya hs θ rfl
      bounds.1 bounds.2 (Or.inl (pos_length ne₂.symm))
    simp only [neg_one_mul,← sub_eq_add_neg] at zb
    let h : SectorAt t x (l-Real.pi*θ) l :=
      ⟨b,a,bp,ap,by
        have xz : x+b • ray (l-Real.pi*θ)=z := by rw [← zb]; abel
        rw [xy,xz]; exact List.Perm.cons _ (List.Perm.swap _ _ _)⟩
    simpa only [sub_sub_cancel] using angularMeasure_sector h (by linarith) (by linarith)
  · have hs : 0 ≤ (1:ℝ)*det (ray l) (z-x) := by
      rw [dt] at pos; simpa only [one_mul] using (nonneg_of_mul_nonneg_right pos.le ap)
    obtain ⟨b,bp,zb⟩ := apex_direction x y z l a 1 ap (Or.inl rfl) ya hs θ rfl
      bounds.1 bounds.2 (Or.inl (pos_length ne₂.symm))
    simp only [one_mul] at zb
    let h : SectorAt t x l (l+Real.pi*θ) :=
      ⟨a,b,ap,bp,by
        have xz : x+b • ray (l+Real.pi*θ)=z := by rw [← zb]; abel
        rw [xy,xz]; exact List.Perm.refl _⟩
    simpa only [add_sub_cancel_left] using angularMeasure_sector h (by linarith) (by linarith)


private theorem inner_direction (l : ℝ) (w : Point) (h : 0 < det (ray l) w) :
    ∃ q r : ℝ, l < q ∧ q < l+Real.pi ∧ 0 < r ∧ w=r • ray q := by
  have ne : w≠0 := by rintro rfl; simpa [det] using h
  obtain ⟨a,r,rp,wa⟩ := polar w ne
  let θ : Real.Angle := ((a-l : ℝ) : Real.Angle)
  have sinpos : 0 < Real.sin θ.toReal := by
    rw [Real.Angle.sin_toReal]
    change 0 < Real.sin (a-l)
    have eq : det (ray l) w = r*Real.sin (a-l) := by
      rw [wa,← det_ray]; dsimp [det]; ring
    rw [eq] at h
    exact (mul_pos_iff_of_pos_left rp).mp h
  have pos : 0 < θ.toReal := by
    by_contra! n
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le n (Real.Angle.neg_pi_lt_toReal θ).le).not_gt sinpos
  have top : θ.toReal < Real.pi := lt_of_le_of_ne (Real.Angle.toReal_le_pi θ)
    (fun he => by rw [he,Real.sin_pi] at sinpos; exact lt_irrefl _ sinpos)
  have eq : ((l+θ.toReal : ℝ) : Real.Angle) = (a : Real.Angle) := by
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
    dsimp only [θ]
    rw [Real.Angle.coe_sub]; abel
  have rayEq := congrArg unitVector eq
  exact ⟨l+θ.toReal,r,by linarith,by linarith,rp,by rwa [show ray (l+θ.toReal) = ray a from rayEq]⟩

/-- At a boundary point strictly inside a line segment of a plane convex
body, the incident angular measure is π. Either polygon-side subdivisions or
a side passing straight through another tile vertex are covered. -/
theorem angularMeasure_flat {K : Set Point} (cl : IsClosed K) (cv : Convex ℝ K)
    (inside : (interior K).Nonempty) (x y z : Point) (hy : y ∈ K) (hz : z ∈ K)
    (xy : y≠x) (atx : x ∈ openSegment ℝ y z) (bd : x ∉ interior K) :
    angularMeasure K x = ENNReal.ofReal Real.pi := by
  obtain ⟨b,bi⟩ := inside
  have hx : x∈K := cv.segment_subset hy hz (openSegment_subset_segment ℝ y z atx)
  obtain ⟨f,sep⟩ := geometric_hahn_banach_point_open cv.interior isOpen_interior bd
  have sup : ∀ v ∈ K, f x ≤ f v := by
    intro v hv
    apply closure_minimal (fun w (hw : w ∈ interior K) => (sep w hw).le) (isClosed_Ici.preimage f.continuous)
    simpa [cv.closure_interior_eq_closure_of_nonempty_interior ⟨b,bi⟩] using subset_closure hv
  let U : Point := (f (0,1),-f (1,0))
  have une : U≠0 := by
    intro e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    change f (0,1)=0 at h₁
    change -f (1,0)=0 at h₂
    have ne := sep b bi
    have ze : f.toLinearMap=0 := lin_zero _ (by change f (1,0)=0; linarith) h₁
    have zero (v : Point) : f v=0 := congrArg (fun g : Point →ₗ[ℝ] ℝ => g v) ze
    rw [zero x,zero b] at ne
    exact (lt_irrefl _ ne).elim
  obtain ⟨l,a,ap,ua⟩ := polar U une
  have axes : ∀ w : Point, f w = a*det (ray l) w := by
    intro w
    calc
      f w = det U w := by
        change f.toLinearMap w = _
        rw [lin_expand f.toLinearMap w]
        dsimp [U,det]
        ring
      _ = _ := by rw [ua]; dsimp [det]; ring
  rw [openSegment_eq_image_lineMap] at atx
  obtain ⟨k,hk,ex⟩ := atx
  have blend : (1-k) • (y-x)+k • (z-x) = 0 := by
    rw [AffineMap.lineMap_apply_module] at ex
    apply Prod.ext
    · have e := congrArg Prod.fst ex
      change (1-k)*y.1+k*z.1=x.1 at e
      change (1-k)*(y.1-x.1)+k*(z.1-x.1)=0
      linear_combination e
    · have e := congrArg Prod.snd ex
      change (1-k)*y.2+k*z.2=x.2 at e
      change (1-k)*(y.2-x.2)+k*(z.2-x.2)=0
      linear_combination e
  have kpos := hk.1
  have ksub : 0 < 1-k := sub_pos.mpr hk.2
  have sy : 0 ≤ f (y-x) := by rw [map_sub]; exact sub_nonneg.mpr (sup _ hy)
  have sz : 0 ≤ f (z-x) := by rw [map_sub]; exact sub_nonneg.mpr (sup _ hz)
  have fe := congrArg f blend
  simp only [map_add,map_smul,smul_eq_mul,map_zero] at fe
  have ey : det (ray l) (y-x) = 0 := by
    apply (mul_eq_zero.mp (show a*det (ray l) (y-x)=0 by
      rw [← axes]
      apply (mul_eq_zero.mp (show (1-k)*f (y-x)=0 by
        linarith [mul_nonneg kpos.le sz,mul_nonneg ksub.le sy])).resolve_left ksub.ne')).resolve_left ap.ne'
  have ez : det (ray l) (z-x) = 0 := by
    apply (mul_eq_zero.mp (show a*det (ray l) (z-x)=0 by
      rw [← axes]
      apply (mul_eq_zero.mp (show k*f (z-x)=0 by
        linarith [mul_nonneg ksub.le sy,mul_nonneg kpos.le sz])).resolve_left kpos.ne')).resolve_left ap.ne'
  have coords (w : Point) (e : det (ray l) w=0) : w=dot (ray l) w • ray l := by
    have unit : Real.cos l ^ 2+Real.sin l ^ 2=1 := by linarith only [Real.sin_sq_add_cos_sq l]
    change Real.cos l*w.2-Real.sin l*w.1=0 at e
    apply Prod.ext <;> dsimp [dot,ray]
    · linear_combination -Real.sin l*e - w.1*unit
    · linear_combination Real.cos l*e - w.2*unit
  let c := dot (ray l) (y-x)
  let d := dot (ray l) (z-x)
  have yc : y-x=c • ray l := coords _ ey
  have zd : z-x=d • ray l := coords _ ez
  have nz : c≠0 := by intro e; rw [e,zero_smul] at yc; exact xy (sub_eq_zero.mp yc)
  have opp := congrArg (dot (ray l)) blend
  change _ = _ at opp
  simp only [map_add,map_smul,smul_eq_mul,map_zero] at opp
  change (1-k)*c+k*d=0 at opp
  have reverse : ray (l+Real.pi) = -ray l := by ext <;> simp [ray,Real.sin_add_pi,Real.cos_add_pi]
  have dir (w : Point) (wm : w∈K) (r : ℝ) (e : w-x=r • ray l) :
      (0 < r → (l : Direction) ∈ directions K x) ∧
      (r < 0 → ((l+Real.pi : ℝ) : Direction) ∈ directions K x) := by
    constructor
    · intro hr; exact ⟨hx,r,hr,by change x+r • ray l ∈ K; rw [← e]; simpa using wm⟩
    · intro hr
      refine ⟨hx,-r,neg_pos.mpr hr,?_⟩
      change x+(-r) • ray (l+Real.pi)∈K
      rw [reverse,neg_smul,smul_neg,neg_neg,← e]; simpa using wm
  have ends : ((l : Direction) ∈ directions K x) ∧ ((↑(l+Real.pi) : Direction) ∈ directions K x) := by
    rcases lt_or_gt_of_ne nz with n|p
    · have dp : 0 < d := by
        by_contra! nn
        linarith [mul_neg_of_pos_of_neg ksub n,mul_nonpos_of_nonneg_of_nonpos kpos.le nn]
      exact ⟨(dir _ hz d zd).1 dp,(dir _ hy c yc).2 n⟩
    · have dn : d < 0 := by
        by_contra! nn
        linarith [mul_pos ksub p,mul_nonneg kpos.le nn]
      exact ⟨(dir _ hy c yc).1 p,(dir _ hz d zd).2 dn⟩
  have hb : 0 < det (ray l) (b-x) := by
    apply (mul_pos_iff_of_pos_left ap).mp
    rw [← axes,map_sub]; exact sub_pos.mpr (sep b bi)
  obtain ⟨q,r,ql,qh,rp,br⟩ := inner_direction l (b-x) hb
  have mid : (q : Direction) ∈ directions K x := ⟨hx,r,rp,by
    change x+r • ray q ∈ K; rw [← br]; simpa using interior_subset bi⟩
  have mass := angularMeasure_wedge K cl cv x l q (l+Real.pi) ql qh (by linarith) ends.1 mid ends.2
    (by
      intro v hv
      have lower : 0 ≤ det (ray l) (v-x) := nonneg_of_mul_nonneg_right (by rw [← axes,map_sub]; exact sub_nonneg.mpr (sup _ hv)) ap
      refine ⟨lower,?_⟩
      rw [reverse]
      have eq : det (v-x) (-ray l) = det (ray l) (v-x) := by dsimp [det]; ring
      rwa [eq])
  simpa using mass

/-- Away from its generating points the local angle of a plane convex hull
with nonempty interior is either a half-turn or a full turn. -/
theorem angularMeasure_nonvertex (S : Set Point) (finite : S.Finite)
    (inside : (interior (convexHull ℝ S)).Nonempty) (x : Point)
    (hx : x∈convexHull ℝ S) (notGen : x∉S) :
    angularMeasure (convexHull ℝ S) x = ENNReal.ofReal Real.pi ∨
    angularMeasure (convexHull ℝ S) x = ENNReal.ofReal (2*Real.pi) := by
  by_cases hi : x ∈ interior (convexHull ℝ S)
  · exact Or.inr (angularMeasure_interior hi)
  · have ne : x ∉ (convexHull ℝ S).extremePoints ℝ := fun h => notGen (extremePoints_convexHull_subset h)
    rw [mem_extremePoints_iff_left] at ne
    push_neg at ne
    obtain ⟨y,hy,z,hz,inc,neq⟩ := ne hx
    exact Or.inl (angularMeasure_flat (finite.isClosed_convexHull ℝ) (convex_convexHull _ _)
      inside _ y z hy hz neq inc hi)

end LocalAngles
end RegularPolygonTiling
