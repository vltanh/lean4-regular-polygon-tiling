module

public import RegularPolygonTiling.RealDissection
public import RegularPolygonTiling.PolygonCornerAngle

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Set Fan MeasureTheory LocalAngles

private def roll (s : Triangle) : Triangle := ⟨s.q,s.r,s.p⟩

private theorem roll_nd (s : Triangle) (hs : s.nondegenerate) : (roll s).nondegenerate := by
  have h : (roll s).cross = s.cross := by dsimp [roll,Triangle.cross]; ring
  apply sub_ne_zero.mp
  change (roll s).cross ≠ 0
  rw [h]; exact sub_ne_zero.mpr hs

private theorem roll_region (s : Triangle) : (roll s).region = s.region := by
  unfold Triangle.region roll
  congr 1; ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto

theorem angle_pos (s : Triangle) (hs : s.nondegenerate) :
    0 < angleAt s.p s.q s.r := by
  have h : s.q≠s.r := by
    intro e
    have d : s.cross≠0 := sub_ne_zero.mpr hs
    unfold Triangle.cross at d; rw [e] at d; apply d; ring
  have side : 0 < sideLength s.q s.r := by
    apply Real.sqrt_pos.mpr
    by_contra! hh
    unfold squaredDistance at hh
    have a : (s.q.1-s.r.1)^2=0 := by nlinarith [sq_nonneg (s.q.1-s.r.1),sq_nonneg (s.q.2-s.r.2)]
    have b : (s.q.2-s.r.2)^2=0 := by nlinarith [sq_nonneg (s.q.1-s.r.1),sq_nonneg (s.q.2-s.r.2)]
    exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp a)) (sub_eq_zero.mp (sq_eq_zero_iff.mp b)))
  have nn : 0 ≤ angleAt s.p s.q s.r := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  apply lt_of_le_of_ne nn
  intro e
  rw [← (s.sineScale_spec hs).2.1,← e,mul_zero,Real.sin_zero,mul_zero] at side
  exact lt_irrefl _ side

/-- Tiles containing the point away from all three of their vertices. -/
def passingTiles {n : ℕ} (d : RealDissection n) (x : Point) : Finset (Fin d.count) := by
  classical
  exact Finset.univ.filter fun i => x∈(d.pieces i).region ∧ x∉(d.pieces i).vertices

set_option maxHeartbeats 1000000 in
/-- Each nonvertex tile through the point contributes at least one half-turn
in addition to the angles of the tiles with an actual vertex there. -/
theorem real_weight_with_passing_tiles {N : ℕ} (d : RealDissection N) (x : Point) :
    ∃ m : ℕ, (passingTiles d x).card ≤ m ∧ (angularMeasure (polygon N) x).toReal =
      Real.pi * ((vertexCounts d.pieces x).realWeight d.prototype + m) := by
  classical
  let A := d.prototype.A
  let B := d.prototype.B
  let C := d.prototype.C
  have apos : 0 < A := angle_pos _ d.nd
  have bpos : 0 < B := angle_pos (roll d.prototype) (roll_nd d.prototype d.nd)
  have twiceND := roll_nd (roll d.prototype) (roll_nd d.prototype d.nd)
  have cpos : 0 < C := angle_pos (roll (roll d.prototype)) twiceND
  let pieces := d.pieces
  let P (i : Fin d.count) := if (pieces i).p=x then A else 0
  let Q (i : Fin d.count) := if (pieces i).q=x then B else 0
  let R (i : Fin d.count) := if (pieces i).r=x then C else 0
  have nd (i : Fin d.count) : (pieces i).nondegenerate := by
    apply sub_ne_zero.mp
    change (pieces i).cross ≠ 0
    intro ez
    have e := abs_cross_of_congruent (d.congruent i)
    rw [ez,abs_zero] at e
    exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp e.symm)
  have eqs (i : Fin d.count) : angleAt (pieces i).p (pieces i).q (pieces i).r=A ∧
      angleAt (pieces i).q (pieces i).r (pieces i).p=B ∧
      angleAt (pieces i).r (pieces i).p (pieces i).q=C := by
    simpa [Triangle.angles,A,B,C,pieces,Triangle.A,Triangle.B,Triangle.C] using angles_sss (d.congruent i)
  have localMass (i : Fin d.count) : ∃ n : ℕ, angularMeasure (pieces i).region x =
      ENNReal.ofReal (Real.pi*(P i+Q i+R i+n)) := by
    let s := pieces i
    have ha := eqs i
    have e (p q r : Point) {t : Triangle} (h : t = ⟨p,q,r⟩) (nn : t.nondegenerate) :
        p≠q ∧ q≠r ∧ r≠p := by
      subst t
      change (q.1-p.1)*(r.2-p.2) ≠ (q.2-p.2)*(r.1-p.1) at nn
      constructor
      · rintro rfl; simpa using nn
      constructor
      · rintro rfl; exact nn (mul_comm _ _)
      · rintro rfl; simpa using nn
    obtain ⟨ep,eq,er⟩ := e s.p s.q s.r (show s=⟨s.p,s.q,s.r⟩ from rfl) (nd i)
    by_cases p0 : s.p=x
    · refine ⟨0,?_⟩
      have f := angularMeasure_at_vertex s (nd i)
      have qq : s.q≠x := by rw [← p0]; exact ep.symm
      have rr : s.r≠x := by rw [← p0]; exact er
      rw [ha.1,p0] at f
      simpa only [P,Q,R,show (pieces i).p=x from p0,if_true,if_neg (show (pieces i).q≠x from qq),
        if_neg (show (pieces i).r≠x from rr),Nat.cast_zero,add_zero] using f
    by_cases q0 : s.q=x
    · refine ⟨0,?_⟩
      have f := angularMeasure_at_vertex (roll s) (roll_nd s (nd i))
      rw [roll_region] at f
      have rr : s.r≠x := by rw [← q0]; exact eq.symm
      change angularMeasure s.region s.q=ENNReal.ofReal (Real.pi*angleAt s.q s.r s.p) at f
      rw [ha.2.1,q0] at f
      simpa only [P,Q,R,if_neg (show (pieces i).p≠x from p0),if_pos (show (pieces i).q=x from q0),
        if_neg (show (pieces i).r≠x from rr),Nat.cast_zero,add_zero,zero_add] using f
    by_cases r0 : s.r=x
    · refine ⟨0,?_⟩
      have f := angularMeasure_at_vertex (roll (roll s)) (roll_nd (roll s) (roll_nd s (nd i)))
      rw [roll_region,roll_region] at f
      change angularMeasure s.region s.r=ENNReal.ofReal (Real.pi*angleAt s.r s.p s.q) at f
      rw [ha.2.2,r0] at f
      simpa only [P,Q,R,if_neg (show (pieces i).p≠x from p0),if_neg (show (pieces i).q≠x from q0),
        if_pos (show (pieces i).r=x from r0),Nat.cast_zero,add_zero,zero_add] using f
    have rest : P i+Q i+R i=0 := by
      dsimp only [P,Q,R]
      rw [if_neg (show (pieces i).p ≠ x from p0),
        if_neg (show (pieces i).q ≠ x from q0),
        if_neg (show (pieces i).r ≠ x from r0),add_zero,add_zero]
    by_cases contains : x∈s.region
    · have notGen : x∉s.vertices := by simp [Triangle.vertices,Ne.symm p0,Ne.symm q0,Ne.symm r0]
      rcases angularMeasure_nonvertex s.vertices (by simp [Triangle.vertices])
        (nonempty_inside s (nd i)) x contains notGen with h|h
      · change angularMeasure (pieces i).region x = _ at h
        exact ⟨1,by simpa [rest] using h⟩
      · change angularMeasure (pieces i).region x = _ at h
        exact ⟨2,by simpa [rest,mul_comm] using h⟩
    · exact ⟨0,by simpa [rest] using angularMeasure_of_notMem contains⟩
  choose n hn using localMass
  have meas := tiling_angular_measure pieces nd d.disjoint d.covers x
  have realEq := congrArg ENNReal.toReal meas
  rw [ENNReal.toReal_sum (fun i _ => by rw [hn]; exact ENNReal.ofReal_ne_top)] at realEq
  have nn (i : Fin d.count) : 0 ≤ P i+Q i+R i+n i := by
    dsimp only [P,Q,R]
    split_ifs <;> positivity
  simp only [hn,fun i => ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (nn i)),← Finset.mul_sum,
    Finset.sum_add_distrib] at realEq
  have fiber (f : Fin d.count → Point) (a : ℝ) :
      (∑ i, if f i=x then a else 0) =
        (((Finset.univ.filter (fun i => f i=x)).card : ℕ) : ℝ)*a := by
    rw [← Finset.sum_filter]; simp [nsmul_eq_mul]
  have passing (k : Fin d.count) (hk : k∈passingTiles d x) : 1 ≤ n k := by
    obtain ⟨xt,nv⟩ := (Finset.mem_filter.mp hk).2
    have neq : (pieces k).p≠x ∧ (pieces k).q≠x ∧ (pieces k).r≠x := by
      rcases (show x ≠ (pieces k).p ∧ x ≠ (pieces k).q ∧ x ≠ (pieces k).r by
        simpa only [Triangle.vertices,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] using nv) with ⟨p,q,r⟩
      exact ⟨Ne.symm p,Ne.symm q,Ne.symm r⟩
    by_contra! small
    have eq := hn k
    simp only [P,Q,R,if_neg neq.1,if_neg neq.2.1,if_neg neq.2.2,show n k=0 by omega,Nat.cast_zero,
      add_zero,mul_zero,ENNReal.ofReal_zero] at eq
    rcases angularMeasure_nonvertex (pieces k).vertices (by simp [Triangle.vertices])
      (nonempty_inside (pieces k) (nd k)) x xt nv with left|right
    · exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' (left.symm.trans eq)
    · exact (ENNReal.ofReal_pos.mpr (mul_pos two_pos Real.pi_pos)).ne' (right.symm.trans eq)
  have bound : (passingTiles d x).card≤∑ i,n i := calc
    _ = ∑ _i∈passingTiles d x, 1 := by simp
    _ ≤ ∑ i∈passingTiles d x, n i := Finset.sum_le_sum passing
    _ ≤ ∑ i, n i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  refine ⟨∑ i, n i,bound,?_⟩
  rw [realEq]
  congr 1
  push_cast
  dsimp only [P,Q,R]
  rw [fiber,fiber,fiber]
  simp only [vertexCounts,Counts.realWeight,pieces,A,B,C]

/-- Actual weighted vertex counts. Nonvertex parts of tiles through x
contribute integral multiples of π. -/
theorem real_weight_remainder {N : ℕ} (d : RealDissection N) (x : Point) :
    ∃ m : ℕ, (angularMeasure (polygon N) x).toReal =
      Real.pi * ((vertexCounts d.pieces x).realWeight d.prototype + m) := by
  obtain ⟨m,_,hm⟩ := real_weight_with_passing_tiles d x
  exact ⟨m,hm⟩

private theorem weight_remainder (k : Key) (d : LabelledDissection k) (x : Point) :
    ∃ m : ℕ, (angularMeasure (polygon k.sides) x).toReal =
      Real.pi * ((((vertexCounts d.pieces x).weight k : ℚ) : ℝ) + m) := by
  let D : RealDissection k.sides := ⟨d.prototype,d.nd,d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  obtain ⟨m,h⟩ := real_weight_remainder D x
  have angles : D.prototype.A=(k.a:ℝ)/k.denominator ∧
      D.prototype.B=(k.b:ℝ)/k.denominator ∧ D.prototype.C=(k.c:ℝ)/k.denominator := by
    simpa [D,Triangle.A,Triangle.B,Triangle.C,Triangle.angles,Key.angles,Key.rationals] using d.angles
  refine ⟨m,?_⟩
  rw [h,Counts.realWeight,angles.1,angles.2.1,angles.2.2]
  simp only [D,Counts.weight,Rat.cast_div,Rat.cast_natCast]
  push_cast
  ring

/-- The geometric vertex equations at original corners, straight-through
T-junctions, and ordinary interior vertices. Multiplicities are the actual
counts in the given labelled dissection. -/
theorem labelled_vertex_weights (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides) :
    (∀ x ∈ polygonCorners k.sides, 1 ≤ (vertexCounts d.pieces x).p+
        (vertexCounts d.pieces x).q+(vertexCounts d.pieces x).r ∧
        (vertexCounts d.pieces x).weight k=cornerAngle k.sides) ∧
    ∀ x ∈ tilingVertices k.sides d.pieces, x ∉ polygonCorners k.sides →
      (vertexCounts d.pieces x).weight k=1 ∨ (vertexCounts d.pieces x).weight k=2 := by
  classical
  have realN : (2:ℝ) < k.sides := by exact_mod_cast (show 2 < k.sides by omega)
  have delta : 0 < 1-2/(k.sides:ℝ) ∧ 1-2/(k.sides:ℝ) < 1 := by
    have np : (0:ℝ) < k.sides := by linarith
    exact ⟨sub_pos.mpr ((div_lt_one np).2 realN),by linarith [div_pos two_pos np]⟩
  have positive (x : Point) (h : ∃ i : Fin d.count,
      (d.pieces i).p=x ∨ (d.pieces i).q=x ∨ (d.pieces i).r=x) :
      0 < (vertexCounts d.pieces x).weight k := by
    have pos : 0 < (k.a:ℚ)/k.denominator ∧ 0 < (k.b:ℚ)/k.denominator ∧ 0 < (k.c:ℚ)/k.denominator := by
      have a := angle_pos _ d.nd
      have b := angle_pos (roll d.prototype) (roll_nd d.prototype d.nd)
      have twiceND := roll_nd (roll d.prototype) (roll_nd d.prototype d.nd)
      have c := angle_pos (roll (roll d.prototype)) twiceND
      have eqs : angleAt d.prototype.p d.prototype.q d.prototype.r=(k.a:ℝ)/k.denominator ∧
          angleAt d.prototype.q d.prototype.r d.prototype.p=(k.b:ℝ)/k.denominator ∧
          angleAt d.prototype.r d.prototype.p d.prototype.q=(k.c:ℝ)/k.denominator := by
        simpa [Triangle.angles,Key.angles,Key.rationals] using d.angles
      change 0 < angleAt d.prototype.q d.prototype.r d.prototype.p at b
      change 0 < angleAt d.prototype.r d.prototype.p d.prototype.q at c
      rw [eqs.1] at a; rw [eqs.2.1] at b; rw [eqs.2.2] at c
      constructor
      · exact (Rat.cast_pos (K := ℝ)).mp (by simpa only [Rat.cast_div, Rat.cast_natCast] using a)
      constructor
      · exact (Rat.cast_pos (K := ℝ)).mp (by simpa only [Rat.cast_div, Rat.cast_natCast] using b)
      · exact (Rat.cast_pos (K := ℝ)).mp (by simpa only [Rat.cast_div, Rat.cast_natCast] using c)
    have weights : (vertexCounts d.pieces x).weight k =
        ((vertexCounts d.pieces x).p : ℚ)*((k.a:ℚ)/k.denominator)+
        ((vertexCounts d.pieces x).q : ℚ)*((k.b:ℚ)/k.denominator)+
        ((vertexCounts d.pieces x).r : ℚ)*((k.c:ℚ)/k.denominator) := by
      unfold Counts.weight; push_cast; ring
    rw [weights]
    have cp (f : Fin d.count → Point) (i : Fin d.count) (h : f i=x) :
        (0:ℚ) < (Finset.univ.filter (fun j => f j=x)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i,by simp [h]⟩
    obtain ⟨i,h|h|h⟩ := h
    · have p : (0:ℚ) < (vertexCounts d.pieces x).p := cp _ i h
      linarith [mul_pos p pos.1, mul_nonneg (Nat.cast_nonneg (vertexCounts d.pieces x).q) pos.2.1.le,
        mul_nonneg (Nat.cast_nonneg (vertexCounts d.pieces x).r) pos.2.2.le]
    · have q : (0:ℚ) < (vertexCounts d.pieces x).q := cp _ i h
      linarith [mul_nonneg (Nat.cast_nonneg (vertexCounts d.pieces x).p) pos.1.le, mul_pos q pos.2.1,
        mul_nonneg (Nat.cast_nonneg (vertexCounts d.pieces x).r) pos.2.2.le]
    · have r : (0:ℚ) < (vertexCounts d.pieces x).r := cp _ i h
      linarith [mul_nonneg (Nat.cast_nonneg (vertexCounts d.pieces x).p) pos.1.le,
        mul_nonneg (Nat.cast_nonneg (vertexCounts d.pieces x).q) pos.2.1.le, mul_pos r pos.2.2]
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    let x := vertex k.sides i.val
    let v := vertexCounts d.pieces x
    obtain ⟨m,wm⟩ := weight_remainder k d x
    rw [polygon_corner _ hn i,ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le delta.1.le)] at wm
    have eq := mul_left_cancel₀ Real.pi_ne_zero wm
    have wnn : 0 ≤ v.weight k := by unfold Counts.weight; positivity
    have wr : (0:ℝ) ≤ (v.weight k : ℝ) := by exact_mod_cast wnn
    have mz : m=0 := by
      by_contra nz
      have ge : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith [delta.2]
    rw [mz,Nat.cast_zero,add_zero] at eq
    change 1 - 2 / (k.sides : ℝ) = ((v.weight k : ℚ) : ℝ) at eq
    have we : v.weight k=cornerAngle k.sides := by
      apply (Rat.cast_injective (α := ℝ))
      simpa only [cornerAngle,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] using eq.symm
    refine ⟨?_,we⟩
    change 1 ≤ v.p+v.q+v.r
    by_contra! fail
    have p : v.p=0 := by omega
    have q : v.q=0 := by omega
    have r : v.r=0 := by omega
    have wz : v.weight k=0 := by simp [Counts.weight,p,q,r]
    have eqz : ((v.weight k : ℚ) : ℝ)=0 := by exact_mod_cast wz
    linarith [delta.1]
  · intro x hx nc
    have h : ∃ i : Fin d.count, (d.pieces i).p=x ∨ (d.pieces i).q=x ∨ (d.pieces i).r=x := by
      simp only [tilingVertices,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,nc,false_or] at hx
      rcases hx with (⟨i,h⟩|⟨i,h⟩)|⟨i,h⟩
      · exact ⟨i,Or.inl h⟩
      · exact ⟨i,Or.inr (Or.inl h)⟩
      · exact ⟨i,Or.inr (Or.inr h)⟩
    have isIn (i : Fin d.count) : (d.pieces i).region ⊆ polygon k.sides := by
      rw [← d.covers]
      exact subset_iUnion (fun j => (d.pieces j).region) i
    obtain ⟨i,hi⟩ := h
    have xp : x∈polygon k.sides := by
      apply isIn i
      apply subset_convexHull ℝ {(d.pieces i).p,(d.pieces i).q,(d.pieces i).r}
      rcases hi with h|h|h <;> simp [← h]
    have ni : (d.pieces i).nondegenerate := by
      apply sub_ne_zero.mp
      change (d.pieces i).cross≠0
      intro z
      have e := abs_cross_of_congruent (d.congruent i)
      rw [z,abs_zero] at e
      exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp e.symm)
    have ins := (nonempty_inside _ ni).mono (interior_mono (isIn i))
    let S := Set.range (fun j : Fin k.sides => vertex k.sides j.val)
    have nS : x∉S := by
      rintro ⟨j,rfl⟩
      exact nc (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [polygon_eq] at xp ins
    have vals := angularMeasure_nonvertex S (finite_range _) ins x xp nS
    dsimp only [S] at vals
    rw [← polygon_eq k.sides] at vals
    obtain ⟨m,wm⟩ := weight_remainder k d x
    have wpos := positive x ⟨i,hi⟩
    have pr : (0:ℝ) < (((vertexCounts d.pieces x).weight k : ℚ) : ℝ) := by exact_mod_cast wpos
    have oneOrTwo (z : ℕ) (le : z ≤ 2)
        (eq : (z:ℝ)=(((vertexCounts d.pieces x).weight k : ℚ) : ℝ)+m) :
        (vertexCounts d.pieces x).weight k=1 ∨ (vertexCounts d.pieces x).weight k=2 := by
      have less : m < z := by exact_mod_cast (show (m:ℝ) < (z:ℝ) by linarith)
      interval_cases z <;> interval_cases m <;> norm_num at eq less ⊢ <;>
        first | left; exact_mod_cast (show (((vertexCounts d.pieces x).weight k : ℚ) : ℝ)=1 by linarith)
              | right; exact_mod_cast (show (((vertexCounts d.pieces x).weight k : ℚ) : ℝ)=2 by linarith)
    rcases vals with e|e
    · rw [e,ENNReal.toReal_ofReal Real.pi_pos.le] at wm
      exact oneOrTwo 1 (by decide) (mul_left_cancel₀ Real.pi_ne_zero (by simpa using wm))
    · rw [e,ENNReal.toReal_ofReal (by positivity)] at wm
      exact oneOrTwo 2 (by decide) (mul_left_cancel₀ Real.pi_ne_zero (by simpa only [Nat.cast_ofNat,mul_comm Real.pi (2:ℝ)] using wm))

end RegularPolygonTiling
