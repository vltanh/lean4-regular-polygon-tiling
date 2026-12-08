module

public import RegularPolygonTiling.EdgeDirections
public import RegularPolygonTiling.GridConjugation
public import RegularPolygonTiling.ResidueDescent

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.ConjugateTiling
open Set Fan MismatchRouting CornerArithmetic

def residueAngle (k : Key) (j v : ℕ) : ℝ := (((j*v)%k.denominator:ℕ):ℝ)/k.denominator

def imageTriangle (φ : Point → Point) (t : Triangle) : Triangle := ⟨φ t.p,φ t.q,φ t.r⟩

def imagePoint (F : ℝ ≃+ ℝ) (j : ℕ) (x : Point) : Point :=
  (F x.1,Real.sin ((j:ℝ)*Real.pi/2)*F x.2)

/-- Data needed to add the oriented boundary currents of the conjugate tiles. -/
structure TileImageSpec (k : Key) (d : LabelledDissection k) (j : ℕ) (φ : Point → Point) : Prop where
  injective : Function.Injective φ
  corner : ∀ i,φ (vertex k.sides i)=ray ((j:ℝ)*start k.sides i)
  tileSign : ∀ i,0 < (imageTriangle φ (d.pieces i)).cross*(d.pieces i).cross
  tileAngles : ∀ i,(imageTriangle φ (d.pieces i)).angles=
    [residueAngle k j k.a,residueAngle k j k.b,residueAngle k j k.c]
  collinear : ∀ i x y z,IsTileEdge (d.pieces i) x y z → ∀ u : ℝ,
    φ (AffineMap.lineMap x y u)∈line[ℝ,φ x,φ y]
  gridLine : ∀ x y,OnGrid k (y-x) → ∀ u : ℝ,φ (AffineMap.lineMap x y u)∈line[ℝ,φ x,φ y]
  origin : φ 0=0

theorem TileImageSpec.fanLine {k : Key} {d : LabelledDissection k} {j : ℕ} {φ : Point → Point}
    (spec : TileImageSpec k d j φ) (hn : 3 ≤ k.sides) (dp : 0 < k.denominator)
    (i : Fin k.sides) (x y z : Point) (e : IsTileEdge (sectorTile k.sides i) x y z) (u : ℝ) :
    φ (AffineMap.lineMap x y u)∈line[ℝ,φ x,φ y] :=
  spec.gridLine x y (fan_edge_directions k hn dp i.val e) u

private theorem signed_angle {x y z : Point} {E S P A : ℝ} (rho : 0 < A ∧ A < 1)
    (orientation : 0 < S*E) (sign : S=1 ∨ S= -1) (nz : P≠0)
    (cross : det (y-x) (z-x)=S*P*Real.sin (Real.pi*A))
    (inner : dot (y-x) (z-x)=P*Real.cos (Real.pi*A))
    (length : sideLength x y*sideLength x z=|P|) :
    det (y-x) (z-x)≠0 ∧ angleAt x y z=
      (if 0 < det (y-x) (z-x)*E then A else 1-A) := by
  have sp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos rho.1)
    (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr rho.2)])
  have form : angleAt x y z=Real.arccos ((P*Real.cos (Real.pi*A))/|P|)/Real.pi := by
    change Real.arccos (dot (y-x) (z-x)/(sideLength x y*sideLength x z))/Real.pi=_
    rw [inner,length]
  have zero : det (y-x) (z-x)≠0 := by
    rw [cross]; exact mul_ne_zero (mul_ne_zero (by rcases sign with rfl|rfl <;> norm_num) nz) sp.ne'
  refine ⟨zero,?_⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · have n : det (y-x) (z-x)*E < 0 := by
      rw [cross,show S*P*Real.sin (Real.pi*A)*E=(S*E)*P*Real.sin (Real.pi*A) by ring]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg orientation neg) sp
    rw [if_neg n.not_gt,form,abs_of_neg neg,show P*Real.cos (Real.pi*A)/(-P)= -Real.cos (Real.pi*A) by field_simp [nz],
      ← Real.cos_pi_sub,Real.arccos_cos (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr rho.2)])
        (by linarith [mul_pos Real.pi_pos rho.1])]
    field_simp [Real.pi_ne_zero]
  · have p : 0 < det (y-x) (z-x)*E := by
      rw [cross,show S*P*Real.sin (Real.pi*A)*E=(S*E)*P*Real.sin (Real.pi*A) by ring]
      exact mul_pos (mul_pos orientation pos) sp
    rw [if_pos p,form,abs_of_pos pos,show P*Real.cos (Real.pi*A)/P=Real.cos (Real.pi*A) by field_simp [nz],
      Real.arccos_cos (mul_pos Real.pi_pos rho.1).le
        (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr rho.2)])]
    field_simp [Real.pi_ne_zero]

private theorem ray_length {x y : Point} {r θ : ℝ} (eq : y-x=r • ray θ) : sideLength x y=|r| := by
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  change y.1-x.1=r*Real.cos θ at a
  change y.2-x.2=r*Real.sin θ at b
  unfold sideLength
  have sq : squaredDistance x y=r^2 := by
    unfold squaredDistance
    rw [show x.1-y.1= -(y.1-x.1) by ring,show x.2-y.2= -(y.2-x.2) by ring,a,b]
    linear_combination r^2*(Real.sin_sq_add_cos_sq θ)
  rw [sq,Real.sqrt_sq_eq_abs]

private theorem corner_image {k : Key} {j : ℕ} (hn : 0 < k.sides) (dp : 0 < k.denominator)
    (cop : j.Coprime k.denominator) (φ : Point → Point) (F : ℝ ≃+ ℝ)
    (transform : ∀ x y : Point,∀ q : ℤ,∀ r : ℝ,y-x=r • ray ((q:ℝ)*gridStep (mesh k)) →
      φ y-φ x=F r • ray ((j:ℝ)*((q:ℝ)*gridStep (mesh k))))
    {x y z : Point} (grid : OnGrid k (y-x)) (nd : det (y-x) (z-x)≠0)
    {v : ℕ} (vp : 0 < v) (vd : v < k.denominator) (shape : angleAt x y z=(v:ℝ)/k.denominator) :
    det (φ y-φ x) (φ z-φ x)≠0 ∧ angleAt (φ x) (φ y) (φ z)=
      (if 0 < det (φ y-φ x) (φ z-φ x)*det (y-x) (z-x) then residueAngle k j v else 1-residueAngle k j v) := by
  let b := gridStep (mesh k)
  obtain ⟨t,l,lp,et⟩ := grid
  let θ := (t:ℝ)*b
  let a := Real.pi*((v:ℝ)/k.denominator)
  let s : ℝ := if 0 < det (y-x) (z-x) then 1 else -1
  have sign : s=1 ∨ s= -1 := by dsimp [s]; split <;> simp
  have ori : 0 < s*det (y-x) (z-x) := by
    by_cases pos : 0 < det (y-x) (z-x)
    · simpa only [s,if_pos pos,one_mul] using pos
    · have neg : det (y-x) (z-x) < 0 := lt_of_le_of_ne (le_of_not_gt pos) nd
      simpa only [s,if_neg pos,neg_one_mul] using neg_pos.mpr neg
  have posV : (0:ℝ) < v := by exact_mod_cast vp
  have valid : (v:ℝ) < k.denominator := by exact_mod_cast vd
  have den : (0:ℝ) < k.denominator := by exact_mod_cast dp
  have posN : (0:ℝ) < k.sides := by exact_mod_cast hn
  have nZ : x≠z := by rintro rfl; exact nd (by simp [det])
  have bound : 0 ≤ s*det (ray θ) (z-x) := by
    change y-x=l • ray θ at et
    rw [et] at ori
    have eq : s*det (l • ray θ) (z-x)=l*(s*det (ray θ) (z-x)) := by dsimp [det]; ring
    rw [eq] at ori
    exact (pos_of_mul_pos_right ori lp.le).le
  obtain ⟨h,hp,ez⟩ := apex_direction x y z θ l s lp sign et bound ((v:ℝ)/k.denominator)
    shape (div_pos posV den) ((div_lt_one den).mpr valid) (Or.inl (LocalAngles.pos_length nZ))
  have delta : ((2*k.sides*v:ℕ):ℝ)*b=a := by
    dsimp [a,b,gridStep,mesh]; push_cast; field_simp [den.ne',posN.ne']; ring
  obtain ⟨u,ua⟩ : ∃ u : ℤ,(u:ℝ)*b=θ+s*a := by
    rcases sign with h|h
    · refine ⟨t+(2*k.sides*v:ℕ),?_⟩
      rw [Int.cast_add,Int.cast_natCast,add_mul,delta,h,one_mul]
    · refine ⟨t-(2*k.sides*v:ℕ),?_⟩
      rw [Int.cast_sub,Int.cast_natCast,sub_mul,delta,h,neg_one_mul]; rfl
  have Y := transform x y t l et
  have ezGrid : z-x=h • ray ((u:ℝ)*b) := by rw [ua]; exact ez
  have Z := transform x z u h ezGrid
  change φ y-φ x=F l • ray ((j:ℝ)*θ) at Y
  change φ z-φ x=F h • ray ((j:ℝ)*((u:ℝ)*b)) at Z
  rw [ua] at Z
  let R := residueAngle k j v
  let q := (j*v)/k.denominator
  let η : ℝ := (-1)^q
  have pe : η=1 ∨ η= -1 := neg_one_pow_eq_or ℝ q
  have rv : 0 < (j*v)%k.denominator := by
    by_contra! zero
    have dv : k.denominator∣j*v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact (not_le_of_gt vd) (Nat.le_of_dvd vp (cop.symm.dvd_of_dvd_mul_left dv))
  have rho : 0 < R ∧ R < 1 := ⟨div_pos (by exact_mod_cast rv) den,(div_lt_one den).mpr
    (by exact_mod_cast Nat.mod_lt (j*v) dp)⟩
  have decomp : (j:ℝ)*a=Real.pi*R+(q:ℝ)*Real.pi := by
    have f : (j:ℝ)*v=((j*v)%k.denominator:ℕ)+(k.denominator:ℝ)*q := by
      exact_mod_cast (Nat.mod_add_div (j*v) k.denominator).symm
    dsimp only [a,R,residueAngle]; field_simp [den.ne']
    nlinarith only [f,congrArg (fun x : ℝ => Real.pi*x) f]
  have cs : Real.cos ((j:ℝ)*a)=η*Real.cos (Real.pi*R) := by rw [decomp,Real.cos_add_nat_mul_pi]
  have ss : Real.sin ((j:ℝ)*a)=η*Real.sin (Real.pi*R) := by rw [decomp,Real.sin_add_nat_mul_pi]
  let P := (F l*F h)*η
  have nzl : F l≠0 := by simpa using lp.ne'
  have nzh : F h≠0 := by simpa using hp.ne'
  apply signed_angle rho ori sign (show P≠0 from mul_ne_zero (mul_ne_zero nzl nzh) (pow_ne_zero _ (by norm_num)))
  · rw [Y,Z]
    have eq (u v : Point) (l h : ℝ) : det (l • u) (h • v)=(l*h)*det u v := by dsimp [det]; ring
    rw [eq,det_ray,show (j:ℝ)*(θ+s*a)-(j:ℝ)*θ=s*((j:ℝ)*a) by ring]
    rcases sign with sg|sg <;> simp [sg,ss,P] <;> ring
  · rw [Y,Z]
    have eq (u v : Point) (l h : ℝ) : dot (l • u) (h • v)=(l*h)*dot u v := by dsimp [dot]; ring
    rw [eq,dot_ray,show (j:ℝ)*θ-(j:ℝ)*(θ+s*a)= -(s*((j:ℝ)*a)) by ring]
    rcases sign with sg|sg <;> simp [sg,cs,P] <;> ring
  · rw [ray_length Y,ray_length Z,← abs_mul,show |P|=|F l*F h| by rcases pe with h|h <;> simp [P,h]]

/-- At each positive-half-plane unit, the point transformation sends the
original polygon to its ordered star and sends all triangles with their
oriented corner angles to the residue angles. -/
theorem tile_image_exists (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (j : ℕ) (unit : j.Coprime (mesh k)) (half : 2*(j%k.sides) < k.sides) :
    ∃ φ : Point → Point, TileImageSpec k d j φ := by
  classical
  obtain ⟨ap,ab,bc,total⟩ := key
  have key' := And.intro ap (And.intro ab (And.intro bc total))
  have np : 0 < k.sides := by omega
  have dp : 0 < k.denominator := by omega
  have mp : 0 < mesh k := by unfold mesh; positivity
  have four : 4∣mesh k := ⟨k.sides*k.denominator,by unfold mesh; ring⟩
  have ac : j.Coprime (Area.order k) := unit.of_dvd_right (Nat.lcm_dvd
    (show k.sides∣mesh k from ⟨4*k.denominator,by unfold mesh; ring⟩)
    ⟨2*k.sides,by unfold mesh; ring⟩)
  have cd := unit.of_dvd_right (show k.denominator∣mesh k from dvd_mul_left _ _)
  have sum := area_residue_sum k d hn key' j ac half
  have sumR : residueAngle k j k.a+residueAngle k j k.b+residueAngle k j k.c=1 := by
    have eq : (((j*k.a)%k.denominator:ℕ):ℝ)+(((j*k.b)%k.denominator:ℕ):ℝ)+
        (((j*k.c)%k.denominator:ℕ):ℝ)=k.denominator := by exact_mod_cast sum
    unfold residueAngle
    field_simp [show (k.denominator:ℝ)≠0 by exact_mod_cast dp.ne']
    linarith
  obtain ⟨F,one,cosine,sine⟩ := grid_coordinate_twist mp four unit
  let φ := imagePoint F j
  let eps := Real.sin ((j:ℝ)*Real.pi/2)
  have odd : j%2=1 := by
    have u2 := unit.of_dvd_right ((by decide : 2∣4).trans four)
    by_contra z
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (by omega : 2∣j) (dvd_refl 2) u2
  have jv : (j:ℝ)=2*(((j/2:ℕ):ℝ))+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
  have cz : Real.cos ((j:ℝ)*Real.pi/2)=0 := by
    rw [show (j:ℝ)*Real.pi/2=(((j/2:ℕ):ℝ))*Real.pi+Real.pi/2 by rw [jv]; ring,
      Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi]; ring
  have sq : eps^2=1 := by
    have := Real.sin_sq_add_cos_sq ((j:ℝ)*Real.pi/2)
    rw [cz] at this; simpa [eps] using this
  have enz : eps≠0 := by intro z; rw [z] at sq; norm_num at sq
  have transform (x y : Point) (q : ℤ) (r : ℝ)
      (eq : y-x=r • ray ((q:ℝ)*gridStep (mesh k))) :
      φ y-φ x=F r • ray ((j:ℝ)*((q:ℝ)*gridStep (mesh k))) := by
    have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
    change y.1-x.1=r*Real.cos _ at a
    change y.2-x.2=r*Real.sin _ at b
    apply Prod.ext
    · change F y.1-F x.1=F r*Real.cos _
      rw [← map_sub,a,cosine,mul_assoc]
    · change eps*F y.2-eps*F x.2=F r*Real.sin _
      rw [← mul_sub,← map_sub,b,sine,show (j:ℝ)*(q:ℝ)*gridStep (mesh k)=(j:ℝ)*((q:ℝ)*gridStep (mesh k)) by ring]
      change eps*(F r*eps*Real.sin _)=F r*Real.sin _
      linear_combination (F r*Real.sin ((j:ℝ)*((q:ℝ)*gridStep (mesh k))))*sq
  have grid := edge_directions d hn key'
  have full (i : Fin d.count) :
      0 < (imageTriangle φ (d.pieces i)).cross*(d.pieces i).cross ∧
      (imageTriangle φ (d.pieces i)).angles=[residueAngle k j k.a,residueAngle k j k.b,residueAngle k j k.c] := by
    let t := d.pieces i
    let T := imageTriangle φ t
    have shapes : t.A=(k.a:ℝ)/k.denominator ∧ t.B=(k.b:ℝ)/k.denominator ∧ t.C=(k.c:ℝ)/k.denominator := by
      have eq := (angles_sss (d.congruent i)).trans d.angles
      simpa [Triangle.angles,Triangle.A,Triangle.B,Triangle.C,t,Key.angles,Key.rationals] using eq
    have ep : IsTileEdge t t.p t.q t.r := List.Perm.refl _
    have eq : IsTileEdge t t.q t.r t.p :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    have er : IsTileEdge t t.r t.p t.q :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    have nd : t.nondegenerate := by
      apply sub_ne_zero.mp
      change t.cross ≠ 0
      have h := abs_cross_of_congruent (d.congruent i)
      change |t.cross| = |d.prototype.cross| at h
      exact fun z => (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp (h.symm.trans (abs_eq_zero.mpr z)))
    have run {x y z : Point} {v : ℕ} (edge : IsTileEdge t x y z) (vp : 0 < v) (vd : v < k.denominator)
        (ang : angleAt x y z=(v:ℝ)/k.denominator) := corner_image np dp cd φ F transform
          (grid i x y z edge) (RadialFans.edge_det edge nd) vp vd ang
    obtain ⟨neq,imageA⟩ := run ep ap (by omega) shapes.1
    obtain ⟨_,imageB⟩ := run eq (by omega) (by omega) shapes.2.1
    obtain ⟨_,imageC⟩ := run er (by omega) (by omega) shapes.2.2
    have rot (p q r : Point) :
        det (r-q) (p-q)=det (q-p) (r-p) ∧ det (p-r) (q-r)=det (q-p) (r-p) := by
      constructor <;> dsimp [det] <;> ring
    rw [(rot t.p t.q t.r).1,(rot (φ t.p) (φ t.q) (φ t.r)).1] at imageB
    rw [(rot t.p t.q t.r).2,(rot (φ t.p) (φ t.q) (φ t.r)).2] at imageC
    change T.A=(if 0 < T.cross*t.cross then _ else _) at imageA
    change T.B=(if 0 < T.cross*t.cross then _ else _) at imageB
    change T.C=(if 0 < T.cross*t.cross then _ else _) at imageC
    have orient : 0 < T.cross*t.cross := by
      by_contra neg
      rw [if_neg neg] at imageA imageB imageC
      have tsum := triangle_angle_sum T (sub_ne_zero.mp neq)
      linarith only [tsum,imageA,imageB,imageC,sumR]
    rw [if_pos orient] at imageA imageB imageC
    exact ⟨orient,show [T.A,T.B,T.C]=_ by rw [imageA,imageB,imageC]⟩
  have line (x y : Point) (aligned : OnGrid k (y-x)) (u : ℝ) :
      φ (AffineMap.lineMap x y u)∈line[ℝ,φ x,φ y] := by
    obtain ⟨q,r,rp,edgeGrid⟩ := aligned
    let W := ray ((j:ℝ)*((q:ℝ)*gridStep (mesh k)))
    have Y := transform x y q r edgeGrid
    let p := AffineMap.lineMap x y u
    have diff : p-x=(u*r) • ray ((q:ℝ)*gridStep (mesh k)) := by
      dsimp [p]
      rw [AffineMap.lineMap_apply_module',add_sub_cancel_right,edgeGrid,smul_smul]
      rfl
    have P := transform x p q (u*r) diff
    have rn : F r≠0 := by simpa using rp.ne'
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨F (u*r)/F r,?_⟩
    rw [AffineMap.lineMap_apply_module',Y,smul_smul,div_mul_cancel₀ _ rn,← P]
    abel

  refine ⟨φ,?_,?_,fun i => (full i).1,fun i => (full i).2,
    fun i x y z e => line x y (grid i x y z e),line,by simp [φ,imagePoint]⟩
  · intro p q eq
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    exact Prod.ext (F.injective x) (F.injective (mul_left_cancel₀ enz y))
  · intro i
    let code : ℤ := 4*(k.denominator:ℤ)*i
    have order : (code:ℝ)*gridStep (mesh k)=start k.sides i := by
      dsimp [code,gridStep,mesh,start,halfStep]; push_cast
      field_simp [show (k.sides:ℝ)≠0 by exact_mod_cast np.ne',show (k.denominator:ℝ)≠0 by exact_mod_cast dp.ne'] <;> ring
    have h := transform 0 (vertex k.sides i) code 1 (by simp [order,vertex])
    simpa [φ,imagePoint,order,one] using h

end RegularPolygonTiling.ConjugateTiling
