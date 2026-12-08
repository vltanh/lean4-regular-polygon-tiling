module

public import RegularPolygonTiling.RegularMetric

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Fan MeasureTheory
open scoped ENNReal

namespace SideRatio

/-- The numerator of the quadratic relation after the substitution
t = 1 − (z + z⁻¹)/2. -/
private def lifted (r s u v w : ℚ) : Polynomial ℚ :=
  let X := Polynomial.X (R := ℚ)
  let Z := 2*X
  let N := Z-(X^2+1)
  let C := Polynomial.C (R := ℚ)
  (C r*N + C s*Z)^2 - C u*Z*(C v*Z+C w*N)

private theorem lifted_zero (r s u v w : ℚ) (a : ℝ) :
    Polynomial.aeval (unitAt a) (lifted r s u v w) = 0 ↔
      ((r:ℝ)*(1-Real.cos a)+s)^2=(u:ℝ)*(v+(w:ℝ)*(1-Real.cos a)) := by
  let z := unitAt a
  let t : ℂ := 1-(Real.cos a:ℂ)
  have hn : 2*z-(z^2+1)=(2*z)*t := by
    rw [← doubled_cos a]; dsimp only [z,t]; ring
  have e : Polynomial.aeval z (lifted r s u v w) =
      (2*z)^2 * (((r:ℂ)*t+s)^2-(u:ℂ)*(v+(w:ℂ)*t)) := by
    simp only [lifted,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,
      Polynomial.aeval_X,Polynomial.aeval_C,eq_ratCast]
    rw [hn]; ring
  have nz : 2*z ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [e,mul_eq_zero,or_iff_right (pow_ne_zero _ nz),sub_eq_zero]
  dsimp only [t]
  norm_cast

/-- For every allowed order, a larger real cyclotomic conjugate of
1 − cos(2π/n) preserves rational quadratic equations. -/
private theorem longer_chord (n : ℕ) (hn : AllowedOrder n) :
    let θ := 2*Real.pi/(n:ℝ)
    ∃ y : ℝ, 1-Real.cos θ < y ∧ y ≤ 2 ∧
      ∀ r s u v w : ℚ, ((r:ℝ)*(1-Real.cos θ)+s)^2=(u:ℝ)*(v+(w:ℝ)*(1-Real.cos θ)) →
        ((r:ℝ)*y+s)^2=(u:ℝ)*(v+(w:ℝ)*y) := by
  dsimp only
  let θ := 2*Real.pi/(n:ℝ)
  have nn : 0 < n := by have := hn.1; omega
  have np : 0 < (n:ℝ) := by exact_mod_cast nn
  have pos : 0 < θ := div_pos (mul_pos (by norm_num) Real.pi_pos) np
  have per : (n:ℝ)*θ=2*Real.pi := by dsimp [θ]; field_simp [np.ne']
  obtain ⟨j,jlo,jhi,cop⟩ := interior_unit n hn
  have low : θ < (j:ℝ)*θ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show (1:ℝ) < j by exact_mod_cast jlo) pos
  have high : θ < 2*Real.pi-(j:ℝ)*θ := by
    have hj : (j:ℝ)+1 < n := by exact_mod_cast jhi
    nlinarith [mul_lt_mul_of_pos_right hj pos,per]
  have cc : Real.cos ((j:ℝ)*θ) < Real.cos θ := by
    by_cases h : (j:ℝ)*θ ≤ Real.pi
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi pos.le h low
    · rw [← Real.cos_two_pi_sub ((j:ℝ)*θ)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi pos.le (by linarith) high
  have prim (i : ℕ) (ci : i.Coprime n) : IsPrimitiveRoot (unitAt ((i:ℝ)*θ)) n := by
    unfold unitAt
    have eq : ((((i:ℝ)*θ):ℝ):ℂ)*Complex.I =
        2*(Real.pi:ℂ)*Complex.I*((i:ℂ)/n) := by dsimp [θ]; push_cast; ring
    rw [eq]
    exact Complex.isPrimitiveRoot_exp_of_coprime i n nn.ne' ci
  have pr₁ : IsPrimitiveRoot (unitAt θ) n := by
    simpa only [Nat.cast_one,one_mul] using prim 1 (Nat.coprime_one_left n)
  have pr₂ := prim j (cop.of_dvd_right (dvd_mul_left n 2))
  refine ⟨1-Real.cos ((j:ℝ)*θ),by linarith,by linarith [Real.neg_one_le_cos ((j:ℝ)*θ)],?_⟩
  intro r s u v w h
  exact (lifted_zero r s u v w _).mp (conjugate_zero nn pr₁ pr₂ _
    ((lifted_zero r s u v w θ).mpr h))

/-- The conjugate chord cannot be longer. On changing x to the larger y,
√(y/x) times the old third side exceeds either sign of its conjugate. -/
private theorem radical_exclusion (x y : ℝ) (xp : 0 < x) (gap : x < y)
    (A W B C L : ℚ) (AP : 0 ≤ (A:ℝ)) (WP : 0 ≤ (W:ℝ)) (BP : 0 < (B:ℝ)) (LP : 0 < (L:ℝ))
    (ry0 : 0 ≤ (B:ℝ)+(C:ℝ)*y) (r : ℝ) (rp : 0 ≤ r)
    (rad : r^2=(B:ℝ)+(C:ℝ)*x)
    (edge : ((A:ℝ)+(W:ℝ)*r)^2=(L:ℝ)*x)
    (transfer : ∀ a b c d e : ℚ, ((a:ℝ)*x+b)^2=(c:ℝ)*(d+(e:ℝ)*x) →
      ((a:ℝ)*y+b)^2=(c:ℝ)*(d+(e:ℝ)*y)) : False := by
  have h := transfer (L-W^2*C) (-(A^2+W^2*B)) (4*A^2*W^2) B C
  push_cast at h
  have hx : (L:ℝ)*x-(A:ℝ)^2-(W:ℝ)^2*((B:ℝ)+(C:ℝ)*x)=2*(A:ℝ)*W*r := by
    rw [← rad,← edge]; ring
  have hyn := h (by
    calc
      _ = ((L:ℝ)*x-(A:ℝ)^2-(W:ℝ)^2*((B:ℝ)+(C:ℝ)*x))^2 := by ring
      _ = _ := by rw [hx,← rad]; ring)
  let k := Real.sqrt (y/x)
  let s := Real.sqrt ((B:ℝ)+(C:ℝ)*y)
  have kp : 0 ≤ k := Real.sqrt_nonneg _
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (B:ℝ)+(C:ℝ)*y := Real.sq_sqrt ry0
  have ks : k^2*x=y := by rw [show k^2=y/x from Real.sq_sqrt (div_nonneg (xp.trans gap).le xp.le)]; field_simp
  have kl : 1 < k := by
    have up : 1 < y/x := (one_lt_div xp).2 gap
    have sq : k^2=y/x := Real.sq_sqrt (div_nonneg (xp.trans gap).le xp.le)
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by linarith : 0 ≤ 1+k)]
  have rgt : s < k*r := by
    have larger : 0 < (B:ℝ)*(k^2-1) := mul_pos BP (by nlinarith [kl,sq_nonneg (k-1)])
    have eq : (k*r)^2-s^2=(B:ℝ)*(k^2-1) := by
      rw [mul_pow,rad,ss,← ks]; ring
    by_contra! bad
    nlinarith [mul_self_le_mul_self (mul_nonneg kp rp) bad]
  have lgt : (A:ℝ)+(W:ℝ)*s < k*((A:ℝ)+(W:ℝ)*r) := by
    by_cases wp : (W:ℝ)=0
    · rw [wp,zero_mul,add_zero] at edge
      have ap : 0 < (A:ℝ) := by by_contra! no; rw [le_antisymm no AP] at edge; nlinarith [mul_pos LP xp]
      rw [wp]; nlinarith [mul_pos (sub_pos.mpr kl) ap]
    · have wt := mul_lt_mul_of_pos_left rgt (lt_of_le_of_ne WP (Ne.symm wp))
      nlinarith only [wt,mul_nonneg (sub_nonneg.mpr kl.le) AP]
  have upper : (s*(W:ℝ)+(A:ℝ))^2 < (L:ℝ)*y := by
    have lt := mul_self_lt_mul_self (add_nonneg AP (mul_nonneg WP sp)) lgt
    calc
      _ = ((A:ℝ)+W*s)*((A:ℝ)+W*s) := by ring
      _ < _ := lt
      _ = (L:ℝ)*y := by calc
        _ = k^2*((A:ℝ)+W*r)^2 := by ring
        _ = _ := by rw [edge,← ks]; ring
  have fact : (((L:ℝ)*y)-((A:ℝ)+(W:ℝ)*s)^2) *
      (((L:ℝ)*y)-((A:ℝ)-(W:ℝ)*s)^2)=0 := by
    calc
      _ = (((L:ℝ)-W^2*C)*y + -((A:ℝ)^2+W^2*B))^2 - 4*(A:ℝ)^2*W^2*((B:ℝ)+C*y) := by
        have re : ((L:ℝ)-W^2*C)*y + -((A:ℝ)^2+W^2*B) =
            (L:ℝ)*y-A^2-W^2*s^2 := by rw [ss]; ring
        rw [re,← ss]; ring
      _ = 0 := sub_eq_zero.mpr hyn
  have pos₁ : 0 < (L:ℝ)*y-((A:ℝ)+(W:ℝ)*s)^2 := by linarith only [upper]
  have pos₂ : 0 < (L:ℝ)*y-((A:ℝ)-(W:ℝ)*s)^2 := by nlinarith [mul_nonneg AP (mul_nonneg WP sp)]
  exact (mul_pos pos₁ pos₂).ne' fact


theorem triangle_metric (t : Triangle) (nd : t.nondegenerate) :
    let a := sideLength t.q t.r
    let b := sideLength t.r t.p
    let c := sideLength t.p t.q
    0 < a ∧ 0 < b ∧ 0 < c ∧
      |t.cross|=a*b*Real.sin (Real.pi*t.C) ∧
      c^2 = a^2+b^2-2*a*b*Real.cos (Real.pi*t.C) := by
  obtain ⟨sa,sb,sc,total⟩ := angle_data t nd
  let A := Real.pi*t.A
  let B := Real.pi*t.B
  let C := Real.pi*t.C
  have law : Real.sin A^2+Real.sin B^2-Real.sin C^2=2*Real.sin A*Real.sin B*Real.cos C := by
    have alt : C=Real.pi-(A+B) := by dsimp only [A,B,C]; linarith only [total]
    rw [alt,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_add,Real.cos_add]
    linear_combination -(Real.sin A)^2*(Real.sin_sq_add_cos_sq B) - (Real.sin B)^2*(Real.sin_sq_add_cos_sq A)
  obtain ⟨hp,pa,pb,pc,area⟩ := t.sineScale_spec nd
  change t.sineScale * Real.sin A = _ at pa
  change t.sineScale * Real.sin B = _ at pb
  change t.sineScale * Real.sin C = _ at pc
  change t.sineScale^2*(Real.sin A * Real.sin B * Real.sin C) = _ at area
  change 0 < A at sa; change 0 < B at sb; change 0 < C at sc
  change A+B+C=Real.pi at total
  dsimp only
  rw [← pa,← pb,← pc]
  refine ⟨mul_pos hp (Real.sin_pos_of_pos_of_lt_pi sa (by linarith)),
    mul_pos hp (Real.sin_pos_of_pos_of_lt_pi sb (by linarith)),
    mul_pos hp (Real.sin_pos_of_pos_of_lt_pi sc (by linarith)),?_,?_⟩
  · change |t.cross| = _ * Real.sin C
    rw [← area]; ring
  · change (t.sineScale*Real.sin C)^2= _ - _*Real.cos C
    linear_combination -(t.sineScale)^2*law

end SideRatio

/-- If the sides flanking an unpaired angle in a regular tiling are
commensurable, they have equal length. This uses the actual boundary and
area equations and allows arbitrary T-junctions. -/
theorem paired_sides_equal_of_ratio {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q)
    (ratio : ∃ q : ℚ, sideLength d.prototype.q d.prototype.r =
      (q:ℝ)*sideLength d.prototype.r d.prototype.p) :
    sideLength d.prototype.q d.prototype.r = sideLength d.prototype.r d.prototype.p := by
  classical
  let t := d.prototype
  let a := sideLength t.q t.r
  let b := sideLength t.r t.p
  let c := sideLength t.p t.q
  let θ := 2*Real.pi/(n:ℝ)
  let x := 1-Real.cos θ
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have nt : (2:ℝ) < n := by exact_mod_cast (show 2 < n by have := hn.1; omega)
  have angle0 : 0 < θ := by dsimp [θ]; positivity
  have angleπ : θ < Real.pi := (div_lt_iff₀ np).2 (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr nt)])
  have xp : 0 < x := by
    have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0) angleπ.le angle0
    rw [Real.cos_zero] at lt; exact sub_pos.mpr lt
  have sinp := Real.sin_pos_of_pos_of_lt_pi angle0 angleπ
  obtain ⟨q,hq⟩ := ratio
  change a=(q:ℝ)*b at hq
  obtain ⟨ap,bp,cp,cross,law⟩ := SideRatio.triangle_metric t d.nd
  change 0 < a at ap; change 0 < b at bp; change 0 < c at cp
  change |t.cross|=a*b*Real.sin (Real.pi*t.C) at cross
  change c^2=a^2+b^2-2*a*b*Real.cos (Real.pi*t.C) at law
  have qp : 0 < (q:ℝ) := by
    by_contra! nonpos
    rw [hq] at ap
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg nonpos bp.le)) ap
  change a=b
  by_contra neq
  have q1 : (q:ℝ)≠1 := by intro eq; rw [eq,one_mul] at hq; exact neq hq
  have tiles : Tiles n t := ⟨d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  obtain ⟨s,ss,sa,ca⟩ : ∃ s : ℚ, (s=1 ∨ s = -1) ∧
      Real.sin (Real.pi*t.C)=Real.sin θ ∧ Real.cos (Real.pi*t.C)=(s:ℝ)*Real.cos θ := by
    rcases unpaired_vertex_angle d hn paired with e|e
    · change t.C=2/(n:ℝ) at e
      have he : Real.pi*t.C=θ := by rw [e]; dsimp [θ]; ring
      exact ⟨1,Or.inl rfl,by rw [he],by rw [he]; norm_num⟩
    · change t.C=1-2/(n:ℝ) at e
      have he : Real.pi*t.C=Real.pi-θ := by rw [e]; dsimp [θ]; ring
      exact ⟨-1,Or.inr rfl,by rw [he,Real.sin_pi_sub],by rw [he,Real.cos_pi_sub]; norm_num⟩
  have s2 : (s:ℝ)^2=1 := by rcases ss with h|h <;> rw [h] <;> norm_num
  obtain ⟨m,mp,mv⟩ := tiles_volume n t tiles
  rw [polygon_area n hn.1] at mv
  have mv' := congrArg ENNReal.toReal mv
  change ENNReal.toReal (ENNReal.ofReal ((n:ℝ)*Real.sin θ/2)) =
    ENNReal.toReal (ENNReal.ofReal ((m:ℝ)*|t.cross|/2)) at mv'
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),cross,sa] at mv'
  have area : (m:ℝ)*a*b=n := by
    apply mul_right_cancel₀ sinp.ne'; linarith only [mv']
  let p₀ := vertex n 0
  let p₁ := vertex n 1
  obtain ⟨pn,ch⟩ := firstSide_chord n hn.1
  obtain ⟨fn',sup,face⟩ := firstSide_exposed n hn.1
  obtain ⟨u,v,w,side⟩ := whole_side_counts n t d.nd tiles p₀ p₁ pn _ fn' _ sup face
  let r := c/b
  let A : ℚ := u*q+v
  let B : ℚ := (q-s)^2
  let C : ℚ := 2*s*q
  let L : ℚ := 2*m*q/n
  have Ar : (A:ℝ)=(u:ℝ)*q+v := by simp [A]
  have Br : (B:ℝ)=((q:ℝ)-s)^2 := by simp [B]
  have Cr : (C:ℝ)=2*(s:ℝ)*q := by simp [C]
  have Lr : (L:ℝ)=2*(m:ℝ)*q/n := by simp [L]
  have AP : 0 ≤ (A:ℝ) := by rw [Ar]; positivity
  have BP : 0 < (B:ℝ) := by
    rw [Br]; apply sq_pos_of_ne_zero; apply sub_ne_zero.mpr
    rcases ss with h|h
    · simpa only [h,Rat.cast_one] using q1
    · rw [h]; push_cast; linarith
  have LP : 0 < (L:ℝ) := by rw [Lr]; positivity
  have cr : r*b=c := div_mul_cancel₀ _ bp.ne'
  have r0 : 0 ≤ r := (div_pos cp bp).le
  have rr : r^2=(B:ℝ)+(C:ℝ)*x := by
    rw [Br,Cr]
    apply mul_right_cancel₀ (pow_ne_zero 2 bp.ne')
    rw [← mul_pow,cr,law,ca,hq]
    dsimp [x]
    linear_combination -b^2*(s2)
  have chsq : (sideLength p₀ p₁)^2=2*x := by
    change (Real.sqrt _)^2=2*x
    rw [Real.sq_sqrt (show 0 ≤ squaredDistance p₀ p₁ by unfold squaredDistance; positivity)]
    exact ch
  have side' : sideLength p₀ p₁=b*((A:ℝ)+(w:ℝ)*r) := by
    change sideLength p₀ p₁=(u:ℝ)*a+(v:ℝ)*b+(w:ℝ)*c at side
    rw [Ar,side,hq,← cr]; ring
  have edge : ((A:ℝ)+(w:ℝ)*r)^2=(L:ℝ)*x := by
    rw [side',mul_pow] at chsq
    have ar : (m:ℝ)*q*b^2=n := by rw [← area,hq]; ring
    rw [Lr]
    calc
      _ = ((m:ℝ)*q*b^2/n)*((A:ℝ)+(w:ℝ)*r)^2 := by rw [ar,div_self np.ne',one_mul]
      _ = ((m:ℝ)*q/n)*(b^2*((A:ℝ)+(w:ℝ)*r)^2) := by ring
      _ = _ := by rw [chsq]; ring
  obtain ⟨y,xy,yle,transfer⟩ := SideRatio.longer_chord n hn
  have posRad : 0 ≤ (B:ℝ)+(C:ℝ)*y := by
    rw [Br,Cr]
    have yy : 0 ≤ y := le_of_lt (xp.trans xy)
    rcases ss with h|h
    · rw [h,Rat.cast_one]
      positivity
    · rw [h,Rat.cast_neg,Rat.cast_one]
      have eq : ((q:ℝ)- -1)^2 + 2*(-1)*(q:ℝ)*y = ((q:ℝ)-1)^2 + 2*q*(2-y) := by ring
      rw [eq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) qp.le) (sub_nonneg.mpr yle))
  exact SideRatio.radical_exclusion x y xp xy A w B C L AP (by positivity) BP LP posRad r r0 rr edge transfer

/-- The nonnegative rational combinations of two lengths. This is the
side condition used to start the directed edge argument of Laczkovich. -/
def InSideCone (a b c : ℝ) : Prop :=
  ∃ u v : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ a = (u:ℝ)*b+(v:ℝ)*c

/-- If each of the paired lengths lies in the cone of the other two lengths,
eliminating the third length makes the paired lengths commensurable. -/
theorem paired_ratio_of_cones {a b c : ℝ} (bp : 0 < b)
    (ha : InSideCone a b c) (hb : InSideCone b a c) :
    ∃ q : ℚ, a=(q:ℝ)*b := by
  obtain ⟨u,v,up,vp,ea⟩ := ha
  obtain ⟨U,V,Up,Vp,eb⟩ := hb
  by_cases v0 : v=0
  · refine ⟨u,?_⟩
    simpa only [v0,Rat.cast_zero,zero_mul,add_zero] using ea
  have D : 0 < V+v*U := by
    have hv := lt_of_le_of_ne vp (Ne.symm v0)
    by_cases U0 : U=0
    · have V0 : V≠0 := by
        rintro rfl
        simp [U0] at eb
        exact bp.ne' eb
      simpa only [U0,mul_zero,add_zero] using lt_of_le_of_ne Vp (Ne.symm V0)
    · exact add_pos_of_nonneg_of_pos Vp (mul_pos hv (lt_of_le_of_ne Up (Ne.symm U0)))
  have Dr : (V:ℝ)+(v:ℝ)*U≠0 := by exact_mod_cast D.ne'
  refine ⟨(V*u+v)/(V+v*U),?_⟩
  push_cast
  field_simp [Dr]
  linear_combination (V:ℝ)*ea-(v:ℝ)*eb

/-- In the directed edge argument only pairs with an extremal side remain:
at least one of the paired lengths is outside the cone of the other two. -/
theorem paired_sides_equal_of_cones {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q)
    (ha : InSideCone (sideLength d.prototype.q d.prototype.r) (sideLength d.prototype.r d.prototype.p)
      (sideLength d.prototype.p d.prototype.q))
    (hb : InSideCone (sideLength d.prototype.r d.prototype.p) (sideLength d.prototype.q d.prototype.r)
      (sideLength d.prototype.p d.prototype.q)) :
    sideLength d.prototype.q d.prototype.r = sideLength d.prototype.r d.prototype.p :=
  paired_sides_equal_of_ratio d hn paired (paired_ratio_of_cones (SideRatio.triangle_metric _ d.nd).2.1 ha hb)

end RegularPolygonTiling
