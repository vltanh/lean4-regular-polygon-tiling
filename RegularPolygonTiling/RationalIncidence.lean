module

public import RegularPolygonTiling.LocalVertexWeights

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Fan Set LocalAngles

private theorem noncorner_polygon_measure {N : ℕ} (d : RealDissection N) (x : Point)
    (hx : x ∈ tilingVertices N d.pieces) (h : x∉polygonCorners N) :
    angularMeasure (polygon N) x = ENNReal.ofReal Real.pi ∨
    angularMeasure (polygon N) x = ENNReal.ofReal (2*Real.pi) := by
  classical
  have sub (i : Fin d.count) : (d.pieces i).region ⊆ polygon N := by
    rw [← d.covers]
    exact subset_iUnion (fun j => (d.pieces j).region) i
  have incident : ∃ i : Fin d.count, x∈(d.pieces i).region := by
    simp only [tilingVertices,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,h,false_or] at hx
    rcases hx with (⟨i,hi⟩|⟨i,hi⟩)|⟨i,hi⟩ <;> refine ⟨i,subset_convexHull ℝ _ ?_⟩ <;> simp [Triangle.vertices,← hi]
  obtain ⟨i,xi⟩ := incident
  have nd : (d.pieces i).nondegenerate := by
    apply sub_ne_zero.mp
    change (d.pieces i).cross ≠ 0
    intro ez
    have eq := abs_cross_of_congruent (d.congruent i)
    rw [ez,abs_zero] at eq
    exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp eq.symm)
  let S := Set.range (fun j : Fin N => vertex N j.val)
  have xp := sub i xi
  have ins := (nonempty_inside _ nd).mono (interior_mono (sub i))
  rw [polygon_eq] at xp ins
  have ns : x∉S := by rintro ⟨j,rfl⟩; exact h (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have vals := angularMeasure_nonvertex S (finite_range _) ins x xp ns
  dsimp only [S] at vals
  rw [← polygon_eq N] at vals
  exact vals

/-- The local angle equations at actual vertices before rationality of the
tile angles has been deduced. -/
theorem real_vertex_sums {N : ℕ} (d : RealDissection N) (hn : 3 ≤ N) :
    (∀ x ∈ polygonCorners N, (vertexCounts d.pieces x).realWeight d.prototype=1-2/(N:ℝ)) ∧
    ∀ x ∈ tilingVertices N d.pieces, x∉polygonCorners N →
      ∃ b : ℕ, b ≤ 2 ∧ (vertexCounts d.pieces x).realWeight d.prototype=(b:ℝ) := by
  have rp : (2:ℝ) < N := by exact_mod_cast (show 2 < N by omega)
  have np : (0:ℝ) < N := by linarith
  have wpos (v : Counts) : 0 ≤ v.realWeight d.prototype := by
    have a : 0 < d.prototype.A := angle_pos _ d.nd
    have rot (s : Triangle) (hs : s.nondegenerate) : (Triangle.mk s.q s.r s.p).nondegenerate := by
      apply sub_ne_zero.mp
      have eq : (Triangle.mk s.q s.r s.p).cross=s.cross := by unfold Triangle.cross; ring
      change (Triangle.mk s.q s.r s.p).cross≠0; rw [eq]; exact sub_ne_zero.mpr hs
    let t := Triangle.mk d.prototype.q d.prototype.r d.prototype.p
    let u := Triangle.mk t.q t.r t.p
    have nt : t.nondegenerate := rot d.prototype d.nd
    have b : 0 < d.prototype.B := angle_pos t nt
    have c : 0 < d.prototype.C := angle_pos u (rot t nt)
    unfold Counts.realWeight; positivity
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m,wm⟩ := real_weight_remainder d (vertex N i.val)
    have lo : 0 ≤ 1-2/(N:ℝ) := sub_nonneg.mpr ((div_le_one np).mpr rp.le)
    have hi : 1-2/(N:ℝ) < 1 := by linarith [div_pos two_pos np]
    rw [polygon_corner N hn i,ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le lo)] at wm
    have eq := mul_left_cancel₀ Real.pi_ne_zero wm
    have mz : m=0 := by
      by_contra nz
      have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith [wpos (vertexCounts d.pieces (vertex N i.val))]
    simpa [mz] using eq.symm
  · intro x hx nc
    obtain ⟨m,wm⟩ := real_weight_remainder d x
    have aux (k : ℕ) (hh : k ≤ 2) (eq : (k:ℝ)=(vertexCounts d.pieces x).realWeight d.prototype+m) :
        ∃ b : ℕ, b ≤ 2 ∧ (vertexCounts d.pieces x).realWeight d.prototype=(b:ℝ) := by
      have le : m ≤ k := by exact_mod_cast (show (m:ℝ) ≤ k by linarith [wpos (vertexCounts d.pieces x)])
      exact ⟨k-m,by omega,by rw [Nat.cast_sub le]; linarith⟩
    rcases noncorner_polygon_measure d x hx nc with e|e
    · rw [e,ENNReal.toReal_ofReal Real.pi_pos.le] at wm
      exact aux 1 (by decide) (mul_left_cancel₀ Real.pi_ne_zero (by simpa using wm))
    · rw [e,ENNReal.toReal_ofReal (by positivity)] at wm
      exact aux 2 (by decide) (mul_left_cancel₀ Real.pi_ne_zero (by simpa only [Nat.cast_ofNat,mul_comm Real.pi (2:ℝ)] using wm))

/-- The right-hand side of each incidence equation is rational. -/
theorem real_incidence_rational {N : ℕ} (d : RealDissection N) (hn : 3 ≤ N)
    (x : Point) (hx : x ∈ tilingVertices N d.pieces) :
    ∃ q : ℚ, (q : ℝ)=(vertexCounts d.pieces x).realWeight d.prototype := by
  obtain ⟨corner,other⟩ := real_vertex_sums d hn
  by_cases hc : x∈polygonCorners N
  · exact ⟨cornerAngle N,by rw [corner x hc]; simp [cornerAngle]⟩
  · obtain ⟨b,_,hb⟩ := other x hx hc
    exact ⟨b,by rw [hb]; norm_num⟩

/-- Cramer's rule applied to the real angles and two actual incidence rows,
with the triangle angle sum as the third equation. -/
theorem rational_angles_of_independent_rows {N : ℕ} (d : RealDissection N) (hn : 3 ≤ N)
    (h : d.independentRows) :
    ∃ a b c : ℚ, (a:ℝ)=d.prototype.A ∧ (b:ℝ)=d.prototype.B ∧ (c:ℝ)=d.prototype.C := by
  obtain ⟨x,hx,y,hy,ne⟩ := h
  let U := vertexCounts d.pieces x
  let V := vertexCounts d.pieces y
  obtain ⟨q,eq₁⟩ := real_incidence_rational d hn x hx
  obtain ⟨r,eq₂⟩ := real_incidence_rational d hn y hy
  let p₁ : ℚ := (U.p:ℚ)-U.r
  let s₁ : ℚ := (U.q:ℚ)-U.r
  let p₂ : ℚ := (V.p:ℚ)-V.r
  let s₂ : ℚ := (V.q:ℚ)-V.r
  let q₁ : ℚ := q-U.r
  let q₂ : ℚ := r-V.r
  let D := p₁*s₂-s₁*p₂
  have nz : D ≠ 0 := ne
  have nzr : (D:ℝ) ≠ 0 := by exact_mod_cast nz
  let a := (q₁*s₂-s₁*q₂)/D
  let b := (p₁*q₂-q₁*p₂)/D
  have sum := triangle_angle_sum d.prototype d.nd
  have eq (u : Counts) (q : ℚ) (e : (q:ℝ)=u.realWeight d.prototype) :
      (q:ℝ)-u.r = ((u.p:ℝ)-u.r)*d.prototype.A+((u.q:ℝ)-u.r)*d.prototype.B := by
    unfold Counts.realWeight at e
    linear_combination e + (u.r:ℝ)*sum
  have l₁ : (q₁:ℝ) = (p₁:ℝ)*d.prototype.A+(s₁:ℝ)*d.prototype.B := by
    simpa only [q₁,p₁,s₁,Rat.cast_sub,Rat.cast_natCast] using eq U q eq₁
  have l₂ : (q₂:ℝ) = (p₂:ℝ)*d.prototype.A+(s₂:ℝ)*d.prototype.B := by
    simpa only [q₂,p₂,s₂,Rat.cast_sub,Rat.cast_natCast] using eq V r eq₂
  have ca : (a:ℝ)=d.prototype.A := by
    dsimp only [a]; rw [Rat.cast_div,div_eq_iff nzr]
    simp only [D,Rat.cast_sub,Rat.cast_mul]
    linear_combination (s₂:ℝ)*l₁ - (s₁:ℝ)*l₂
  have cb : (b:ℝ)=d.prototype.B := by
    dsimp only [b]; rw [Rat.cast_div,div_eq_iff nzr]
    simp only [D,Rat.cast_sub,Rat.cast_mul]
    linear_combination (p₁:ℝ)*l₂ - (p₂:ℝ)*l₁
  exact ⟨a,b,1-a-b,ca,cb,by push_cast; rw [ca,cb]; linarith⟩

/-- Clearing the least common denominator of an already sorted positive
rational angle triple preserves the values and produces a normalized key. -/
private theorem sorted_packing (N : ℕ) (a b c : ℚ) (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (sum : a+b+c=1) :
    ∃ k : Key, k.sides=N ∧ k.qa=a ∧ k.qb=b ∧ k.qc=c ∧
      (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator ∧
        pack k.sides k.qa k.qb k.qc = k) := by
  let D := Nat.lcm a.den (Nat.lcm b.den c.den)
  let num (v : ℚ) := v.num.natAbs*(D/v.den)
  let k : Key := ⟨N,num a,num b,num c,D⟩
  have den : 0 < D := Nat.lcm_pos a.den_pos (Nat.lcm_pos b.den_pos c.den_pos)
  have den' : (0:ℚ) < D := by exact_mod_cast den
  have clear (v : ℚ) (pv : 0 ≤ v) (dv : v.den ∣ D) : (num v:ℚ) = v*(D:ℚ) := by
    have natabs : (v.num.natAbs : ℤ) = v.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr pv)
    have na : (v.num.natAbs : ℚ) = (v.num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) natabs
    have nd : ((D/v.den : ℕ):ℚ)*(v.den:ℚ)=(D:ℚ) := by exact_mod_cast Nat.div_mul_cancel dv
    have vden : (v.den:ℚ)≠0 := by exact_mod_cast v.den_ne_zero
    have n : (v.num:ℚ) = v*(v.den:ℚ) := (div_eq_iff vden).mp v.num_div_den
    dsimp [num]
    rw [Nat.cast_mul,na,n,← nd]
    ring
  have ea := clear a pa.le (Nat.dvd_lcm_left _ _)
  have eb := clear b (pa.le.trans ab) ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
  have ec := clear c (pa.le.trans (ab.trans bc)) ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  have va : k.qa=a := (div_eq_iff den'.ne').2 ea
  have vb : k.qb=b := (div_eq_iff den'.ne').2 eb
  have vc : k.qc=c := (div_eq_iff den'.ne').2 ec
  refine ⟨k,rfl,va,vb,vc,?_,?_,?_,?_,?_⟩
  · change 0 < num a
    exact_mod_cast (show (0:ℚ) < num a by rw [ea]; exact mul_pos pa den')
  · change num a ≤ num b
    exact_mod_cast (show (num a:ℚ) ≤ num b by rw [ea,eb]; exact mul_le_mul_of_nonneg_right ab den'.le)
  · change num b ≤ num c
    exact_mod_cast (show (num b:ℚ) ≤ num c by rw [eb,ec]; exact mul_le_mul_of_nonneg_right bc den'.le)
  · change num a+num b+num c=D
    exact_mod_cast (show (num a:ℚ)+num b+num c=D by rw [ea,eb,ec,← add_mul,← add_mul,sum,one_mul])
  · rw [va,vb,vc]
    change pack N a b c=k
    simp only [pack,min_eq_left bc,min_eq_left ab,max_eq_right bc,max_eq_right (ab.trans bc),
      show a+b+c-a-c=b by ring] <;> rfl

/-- A sorted, irregular Euclidean dissection with independent rows has a
normalized key with the same triangle angles and the same irregular counts. -/
theorem key_of_sorted_irregular {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (ab : d.prototype.A ≤ d.prototype.B) (bc : d.prototype.B ≤ d.prototype.C)
    (irr : d.irregular) (rank : d.independentRows) :
    ∃ (k : Key) (D : LabelledDissection k), k.sides=n ∧ k.angles=d.prototype.angles ∧
      (0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator ∧
        pack k.sides k.qa k.qb k.qc=k) ∧ D.irregular := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := rational_angles_of_independent_rows d hn.1 rank
  have pa : 0 < a := by exact_mod_cast (show (0:ℝ) < (a:ℝ) by rw [ha]; exact angle_pos _ d.nd)
  have qab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ (b:ℝ) by rwa [ha,hb])
  have qbc : b ≤ c := by exact_mod_cast (show (b:ℝ) ≤ (c:ℝ) by rwa [hb,hc])
  have sum : a+b+c=1 := by
    exact_mod_cast (show (a:ℝ)+(b:ℝ)+(c:ℝ)=1 by rw [ha,hb,hc]; exact triangle_angle_sum _ d.nd)
  obtain ⟨k,kn,ka,kb,kc,normal⟩ := sorted_packing n a b c pa qab qbc sum
  subst n
  have angles : d.prototype.angles=k.angles := by
    change [d.prototype.A,d.prototype.B,d.prototype.C]=[(k.qa:ℝ),(k.qb:ℝ),(k.qc:ℝ)]
    rw [ka,kb,kc,ha,hb,hc]
  let D : LabelledDissection k := ⟨d.prototype,d.nd,angles,d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  exact ⟨k,D,rfl,angles.symm,normal,irr⟩

/-- The only input for extracting the normalized angle key of a sorted
irregular dissection is the independent pair of actual vertex rows. -/
theorem irregular_rational_reduction (regular : RegularTilingAngleLaw)
    (rank : IrregularIncidenceRankLaw) : IrregularRationalReduction := by
  intro n s hn h nc
  obtain ⟨d,perm,ab,bc⟩ := sorted_dissection h
  have irr : d.irregular := by
    by_contra hi
    rcases regular n hn d hi with hc|hc
    · exact nc (Or.inl (perm.symm.trans hc))
    · exact nc (Or.inr (perm.symm.trans hc))
  obtain ⟨k,D,kn,angles,normal,irregular⟩ := key_of_sorted_irregular d hn ab bc irr (rank n hn d irr)
  exact ⟨k,D,kn,by rw [angles]; exact perm,normal,irregular⟩

end RegularPolygonTiling
