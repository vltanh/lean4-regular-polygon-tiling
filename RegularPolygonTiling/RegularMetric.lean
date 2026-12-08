module

public import RegularPolygonTiling.RegularVertexAngles

@[expose] public section
noncomputable section
namespace RegularPolygonTiling

/-- Pairwise commensurability of the sides. The middle side is nonzero in
every application. -/
def Triangle.commensurableSides (t : Triangle) : Prop :=
  ∃ a b : ℚ, sideLength t.q t.r = (a:ℝ)*sideLength t.r t.p ∧
    sideLength t.p t.q = (b:ℝ)*sideLength t.r t.p

/-- The metric alternative in the regular-tiling structure theorem for a
regular polygon, with the labels chosen to have equal first and second
multiplicities. The three sides are commensurable or the paired sides agree. -/
def RegularMetricLaw : Prop :=
  ∀ n, AllowedOrder n → ∀ d : RealDissection n,
    (∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) →
    sideLength d.prototype.q d.prototype.r=sideLength d.prototype.r d.prototype.p ∨
      d.prototype.commensurableSides

private theorem no_rational_turn_cos (n : ℕ) (hn : AllowedOrder n) :
    ¬ ∃ q : ℚ, Real.cos (Real.pi*(2/(n:ℝ))) = q := by
  rintro ⟨q,hq⟩
  let r : ℚ := 2/(n:ℚ)
  have nr : (2:ℚ) < n := by exact_mod_cast (show 2 < n by have := hn.1; omega)
  have pos : (0:ℚ) < n := by linarith
  have cc : Real.cos ((r:ℝ)*Real.pi)=(q:ℝ) := by
    simpa [r,mul_comm] using hq
  have vals := niven_angle_div_pi_eq ⟨q,cc⟩
    (show r∈Set.Icc 0 1 from ⟨div_nonneg (by norm_num) pos.le,(div_le_one pos).mpr nr.le⟩)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at vals
  have h3 : (n:ℚ)≠3 := by exact_mod_cast hn.2.1
  have h4 : (n:ℚ)≠4 := by exact_mod_cast hn.2.2.1
  have h6 : (n:ℚ)≠6 := by exact_mod_cast hn.2.2.2
  rcases vals with e|e|e|e|e <;> dsimp only [r] at e <;>
    field_simp [pos.ne'] at e <;> grind

theorem angle_data (t : Triangle) (h : t.nondegenerate) :
    0 < Real.pi*t.A ∧ 0 < Real.pi*t.B ∧ 0 < Real.pi*t.C ∧
      Real.pi*t.A + Real.pi*t.B + Real.pi*t.C=Real.pi := by
  have rot (s : Triangle) (hs : s.nondegenerate) : (Triangle.mk s.q s.r s.p).nondegenerate := by
    apply sub_ne_zero.mp
    have eq : (Triangle.mk s.q s.r s.p).cross=s.cross := by unfold Triangle.cross; ring
    change (Triangle.mk s.q s.r s.p).cross≠0; rw [eq]; exact sub_ne_zero.mpr hs
  let a := Triangle.mk t.q t.r t.p
  let b := Triangle.mk a.q a.r a.p
  have ha : a.nondegenerate := rot t h
  exact ⟨mul_pos Real.pi_pos (angle_pos t h),mul_pos Real.pi_pos (angle_pos a ha),
    mul_pos Real.pi_pos (angle_pos b (rot a ha)),by rw [← mul_add,← mul_add,triangle_angle_sum t h,mul_one]⟩

private theorem rational_cos_of_commensurable (t : Triangle) (ht : t.nondegenerate)
    (he : t.commensurableSides) : ∃ q : ℚ, Real.cos (Real.pi*t.C)=q := by
  let A := Real.pi*t.A
  let B := Real.pi*t.B
  let C := Real.pi*t.C
  obtain ⟨ap,bp,cp,total⟩ := angle_data t ht
  change 0 < A at ap; change 0 < B at bp; change 0 < C at cp; change A+B+C=Real.pi at total
  obtain ⟨a,b,sa,sb⟩ := he
  obtain ⟨pos,p,q,r,_⟩ := t.sineScale_spec ht
  change t.sineScale*Real.sin A=_ at p
  change t.sineScale*Real.sin B=_ at q
  change t.sineScale*Real.sin C=_ at r
  rw [← p,← q] at sa
  rw [← r,← q] at sb
  have ea : Real.sin A=(a:ℝ)*Real.sin B := by
    apply mul_left_cancel₀ pos.ne'; linear_combination sa
  have eb : Real.sin C=(b:ℝ)*Real.sin B := by
    apply mul_left_cancel₀ pos.ne'; linear_combination sb
  have spa := Real.sin_pos_of_pos_of_lt_pi ap (by linarith)
  have spb := Real.sin_pos_of_pos_of_lt_pi bp (by linarith)
  have nz : (a:ℝ)≠0 := by intro e; rw [e,zero_mul] at ea; exact spa.ne' ea
  have law : Real.sin A^2+Real.sin B^2-Real.sin C^2=2*Real.sin A*Real.sin B*Real.cos C := by
    rw [show C=Real.pi-(A+B) by linarith,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_add,Real.cos_add]
    linear_combination -(Real.sin A)^2*(Real.sin_sq_add_cos_sq B) - (Real.sin B)^2*(Real.sin_sq_add_cos_sq A)
  rw [ea,eb] at law
  have cancel : (2*(a:ℝ))*Real.cos C=(a:ℝ)^2+1-(b:ℝ)^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 spb.ne'); linear_combination -law
  refine ⟨(a^2+1-b^2)/(2*a),?_⟩
  push_cast
  apply (eq_div_iff (mul_ne_zero (by norm_num) nz)).2
  linarith only [cancel]

/-- A regular-labelled tiling at an allowed order always has two
incommensurable sides. -/
theorem regular_sides_incommensurable {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) :
    ¬ d.prototype.commensurableSides := by
  intro eq
  obtain ⟨q,h⟩ := rational_cos_of_commensurable d.prototype d.nd eq
  apply no_rational_turn_cos n hn
  rcases unpaired_vertex_angle d hn paired with e|e
  · exact ⟨q,by rwa [e] at h⟩
  · rw [e,mul_sub,mul_one,Real.cos_pi_sub] at h
    exact ⟨-q,by push_cast; linarith only [h]⟩

private theorem paired_shape {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q)
    (metric : RegularMetricLaw) : d.prototype.angles.Perm (central n) := by
  let t := d.prototype
  have sides := (metric n hn d paired).resolve_right (regular_sides_incommensurable d hn paired)
  obtain ⟨pos,sa,sb,_⟩ := t.sineScale_spec d.nd
  have eqs : Real.sin (Real.pi*t.A)=Real.sin (Real.pi*t.B) :=
    mul_left_cancel₀ pos.ne' (sa.trans (sides.trans sb.symm))
  obtain ⟨ap,bp,cp,sum⟩ := angle_data t d.nd
  let A := Real.pi*t.A
  let B := Real.pi*t.B
  change 0 < A at ap; change 0 < B at bp; change A+B+_=Real.pi at sum
  have avg : 0 < Real.cos ((A+B)/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have e : 2*Real.sin ((A-B)/2)*Real.cos ((A+B)/2)=0 := by rw [← Real.sin_sub_sin]; exact sub_eq_zero.mpr eqs
  have sn : Real.sin ((A-B)/2)=0 := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right avg.ne')).resolve_left (by norm_num)
  have eqab := Real.injOn_sin (show (A-B)/2∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
    (show (0:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
    (by simpa only [Real.sin_zero] using sn)
  have ab : t.A=t.B := mul_left_cancel₀ Real.pi_ne_zero (show A=B by linarith only [eqab])
  have one := triangle_angle_sum t d.nd
  rcases unpaired_vertex_angle d hn paired with turn|corner
  · change t.C=2/(n:ℝ) at turn
    have a : t.A=1/2-1/(n:ℝ) := by linear_combination (one - turn + ab)/2
    change [t.A,t.B,t.C].Perm [1/2-1/(n:ℝ),1/2-1/(n:ℝ),2/(n:ℝ)]
    rw [← ab,a,turn] <;> exact List.Perm.refl _
  · change t.C=1-2/(n:ℝ) at corner
    have a : t.A=1/(n:ℝ) := by linear_combination (one - corner + ab)/2
    apply (tipShapeImpossible n hn ?_).elim
    refine ⟨t,d.nd,?_,d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
    change [t.A,t.B,t.C].Perm [1/(n:ℝ),1/(n:ℝ),1-2/(n:ℝ)]
    rw [← ab,a,corner] <;> exact List.Perm.refl _

/-- The geometric classification of regular tilings requires only the metric
alternative for the two labels of equal multiplicity. -/
theorem regular_center_of_metric (metric : RegularMetricLaw) {n : ℕ} (hn : AllowedOrder n)
    (d : RealDissection n) (reg : ¬d.irregular) : d.prototype.angles.Perm (central n) := by
  classical
  have lift (u : RealDissection n) (h : u.prototype.angles.Perm d.prototype.angles)
      (c : u.prototype.angles.Perm (central n)) : d.prototype.angles.Perm (central n) :=
    h.symm.trans c
  unfold RealDissection.irregular at reg
  by_cases pq : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q
  · exact paired_shape d hn pq metric
  by_cases qr : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).q=(vertexCounts d.pieces j).r
  · apply lift d.cycle d.cycle_shape (paired_shape d.cycle hn ?_ metric)
    simpa only [RealDissection.cycle_vertices,RealDissection.cycle_counts] using qr
  have rp : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).r=(vertexCounts d.pieces j).p := by
    by_contra! no
    push_neg at pq qr
    exact reg ⟨pq,qr,no⟩
  apply lift d.cycle.cycle (d.cycle.cycle_shape.trans d.cycle_shape) (paired_shape d.cycle.cycle hn ?_ metric)
  simpa only [RealDissection.cycle_vertices,RealDissection.cycle_counts] using rp

theorem regular_classification_of_metric (metric : RegularMetricLaw) : RegularTilingAngleLaw :=
  fun _ hn d reg => Or.inl (regular_center_of_metric metric hn d reg)

end RegularPolygonTiling
