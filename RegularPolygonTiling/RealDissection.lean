module

public import RegularPolygonTiling.PublishedReduction
public import RegularPolygonTiling.AngularPacking

@[expose] public section
noncomputable section
namespace RegularPolygonTiling

/-- A Euclidean dissection before any assertion about the rationality of its angles. -/
structure RealDissection (n : ℕ) where
  prototype : Triangle
  nd : prototype.nondegenerate
  count : ℕ
  positive : 0 < count
  pieces : Fin count → Triangle
  congruent : ∀ i, (pieces i).congruent prototype
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)
  covers : (⋃ i, (pieces i).region) = polygon n

def Triangle.A (t : Triangle) := angleAt t.p t.q t.r
def Triangle.B (t : Triangle) := angleAt t.q t.r t.p
def Triangle.C (t : Triangle) := angleAt t.r t.p t.q

def Counts.realWeight (v : Counts) (s : Triangle) : ℝ := v.p*s.A+v.q*s.B+v.r*s.C

def RealDissection.irregular {n : ℕ} (d : RealDissection n) : Prop :=
  let vs := tilingVertices n d.pieces
  let f := vertexCounts d.pieces
  (∃ x ∈ vs, (f x).p ≠ (f x).q) ∧ (∃ x ∈ vs, (f x).q ≠ (f x).r) ∧
    (∃ x ∈ vs, (f x).r ≠ (f x).p)

def Counts.rankDet (u v : Counts) : ℚ :=
  ((u.p:ℚ)-u.r)*((v.q:ℚ)-v.r) - ((u.q:ℚ)-u.r)*((v.p:ℚ)-v.r)

def RealDissection.independentRows {n : ℕ} (d : RealDissection n) : Prop :=
  ∃ x ∈ tilingVertices n d.pieces, ∃ y ∈ tilingVertices n d.pieces,
    (vertexCounts d.pieces x).rankDet (vertexCounts d.pieces y) ≠ 0

/-- Regular congruent tilings of the allowed polygons have canonical shape. -/
def RegularTilingAngleLaw : Prop :=
  ∀ n, AllowedOrder n → ∀ d : RealDissection n, ¬ d.irregular → Canonical n d.prototype.angles

/-- For an irregular tiling two actual incidence rows are independent modulo
the angle-sum row (1,1,1). This is the determinant input used in the proof
of Laczkovich 2012, Lemma 3.2. -/
def IrregularIncidenceRankLaw : Prop :=
  ∀ n, AllowedOrder n → ∀ d : RealDissection n, d.irregular → d.independentRows

def relabel (i : Fin 6) (t : Triangle) : Triangle :=
  ![t,⟨t.p,t.r,t.q⟩,⟨t.q,t.p,t.r⟩,⟨t.q,t.r,t.p⟩,⟨t.r,t.p,t.q⟩,⟨t.r,t.q,t.p⟩] i

private theorem relabel_perm (i : Fin 6) (t : Triangle) :
    IsTileEdge t (relabel i t).p (relabel i t).q (relabel i t).r := by
  fin_cases i <;> dsimp [relabel,IsTileEdge]
  all_goals first
    | exact List.Perm.refl _
    | exact List.Perm.cons _ (List.Perm.swap _ _ _)
    | exact List.Perm.swap _ _ _
    | exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    | exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    | exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

private theorem relabel_region (i : Fin 6) (t : Triangle) : (relabel i t).region = t.region := by
  unfold Triangle.region
  congr 1
  ext x
  simpa using (List.Perm.mem_iff (a := x) (relabel_perm i t))

theorem relabel_nd (i : Fin 6) (t : Triangle) (h : t.nondegenerate) : (relabel i t).nondegenerate := by
  have ne : t.cross≠0 := sub_ne_zero.mpr h
  apply sub_ne_zero.mp
  change (relabel i t).cross≠0
  have eq : (relabel i t).cross = t.cross ∨ (relabel i t).cross = -t.cross := by
    fin_cases i <;> dsimp [relabel,Triangle.cross] <;> first | left; ring_nf; done | right; ring
  rcases eq with e|e
  · rwa [e]
  · rw [e]; exact neg_ne_zero.mpr ne

theorem relabel_congruent (i : Fin 6) {s t : Triangle} (h : s.congruent t) :
    (relabel i s).congruent (relabel i t) := by
  obtain ⟨a,b,c⟩ := h
  have rev (x y : Point) : squaredDistance x y = squaredDistance y x := by unfold squaredDistance; ring
  have a' : squaredDistance s.r s.q=squaredDistance t.r t.q := by simpa only [rev s.r s.q,rev t.r t.q] using a
  have b' : squaredDistance s.p s.r=squaredDistance t.p t.r := by simpa only [rev s.p s.r,rev t.p t.r] using b
  have c' : squaredDistance s.q s.p=squaredDistance t.q t.p := by simpa only [rev s.q s.p,rev t.q t.p] using c
  fin_cases i <;> simp [Triangle.congruent,relabel,a,b,c,a',b',c']

/-- Cyclic relabelling of every tile and of the prototype. -/
def RealDissection.cycle {n : ℕ} (d : RealDissection n) : RealDissection n :=
  ⟨relabel 3 d.prototype,relabel_nd 3 _ d.nd,d.count,d.positive,fun j => relabel 3 (d.pieces j),
    fun j => relabel_congruent 3 (d.congruent j),
    fun j k h => by simpa only [relabel_region] using d.disjoint j k h,
    by simpa only [relabel_region] using d.covers⟩

theorem RealDissection.cycle_shape {n : ℕ} (d : RealDissection n) :
    d.cycle.prototype.angles.Perm d.prototype.angles := ordered_angles (relabel_perm 3 d.prototype)

theorem RealDissection.cycle_counts {n : ℕ} (d : RealDissection n) (x : Point) :
    vertexCounts d.cycle.pieces x = ⟨(vertexCounts d.pieces x).q,(vertexCounts d.pieces x).r,
      (vertexCounts d.pieces x).p⟩ := rfl

theorem RealDissection.cycle_vertices {n : ℕ} (d : RealDissection n) :
    tilingVertices n d.cycle.pieces=tilingVertices n d.pieces := by
  classical
  ext x
  let P := Finset.univ.image (fun j => (d.pieces j).p)
  let Q := Finset.univ.image (fun j => (d.pieces j).q)
  let R := Finset.univ.image (fun j => (d.pieces j).r)
  change x∈polygonCorners n∪(Q∪R∪P) ↔ x∈polygonCorners n∪(P∪Q∪R)
  simp only [Finset.mem_union]
  tauto

/-- Sort all vertex labels simultaneously throughout an arbitrary dissection. -/
theorem sorted_dissection {n : ℕ} {s : List ℝ} (h : Realizes n s) :
    ∃ d : RealDissection n, d.prototype.angles.Perm s ∧
      d.prototype.A ≤ d.prototype.B ∧ d.prototype.B ≤ d.prototype.C := by
  obtain ⟨t,ht,hp,m,hm,p,hcon,hdis,hcover⟩ := h
  have choose : ∃ i : Fin 6, (relabel i t).A ≤ (relabel i t).B ∧
      (relabel i t).B ≤ (relabel i t).C := by
    by_contra! no
    have n₀ := no 0; have n₁ := no 1; have n₂ := no 2
    have n₃ := no 3; have n₄ := no 4; have n₅ := no 5
    dsimp [relabel,Triangle.A,Triangle.B,Triangle.C] at n₀ n₁ n₂ n₃ n₄ n₅
    simp only [angle_reverse t.p t.q t.r,angle_reverse t.q t.r t.p,angle_reverse t.r t.p t.q]
      at n₀ n₁ n₂ n₃ n₄ n₅
    grind
  obtain ⟨i,hi⟩ := choose
  let d : RealDissection n := ⟨relabel i t,relabel_nd i t ht,m,hm,fun j => relabel i (p j),
    fun j => relabel_congruent i (hcon j),fun j k h => by simpa only [relabel_region] using hdis j k h,
    by simpa only [relabel_region] using hcover⟩
  exact ⟨d,(ordered_angles (relabel_perm i t)).trans hp,hi⟩

private def planeComplex (x : Point) : ℂ := ⟨x.1,x.2⟩

private theorem angle_complex (x y z : Point) :
    angleAt x y z = EuclideanGeometry.angle (planeComplex y) (planeComplex x) (planeComplex z) / Real.pi := by
  have norm (a b : Point) : ‖planeComplex b-planeComplex a‖ = Real.sqrt (squaredDistance a b) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1; dsimp [planeComplex,squaredDistance]; ring
  have prod : inner ℝ (planeComplex y-planeComplex x) (planeComplex z-planeComplex x) =
      (y.1-x.1)*(z.1-x.1)+(y.2-x.2)*(z.2-x.2) := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    change ((planeComplex z - planeComplex x) *
      (starRingEnd ℂ) (planeComplex y - planeComplex x)).re = _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, planeComplex]
    ring
  unfold angleAt EuclideanGeometry.angle InnerProductGeometry.angle
  change Real.arccos (_ / _) / Real.pi = Real.arccos (inner ℝ (planeComplex y-planeComplex x)
    (planeComplex z-planeComplex x) / (‖planeComplex y-planeComplex x‖*‖planeComplex z-planeComplex x‖)) / Real.pi
  rw [prod,norm,norm]

theorem triangle_angle_sum (t : Triangle) (ht : t.nondegenerate) : t.A+t.B+t.C = 1 := by
  have ne : planeComplex t.p ≠ planeComplex t.r := by
    intro e
    have eq : t.p=t.r := Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)
    unfold Triangle.nondegenerate at ht
    rw [eq] at ht; simpa using ht
  have sum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (planeComplex t.q) ne
  unfold Triangle.A Triangle.B Triangle.C
  rw [angle_complex,angle_complex,angle_complex,← add_div,← add_div]
  apply (div_eq_iff Real.pi_ne_zero).2
  rw [one_mul]
  rw [EuclideanGeometry.angle_comm (planeComplex t.q) (planeComplex t.p) (planeComplex t.r),
    EuclideanGeometry.angle_comm (planeComplex t.r) (planeComplex t.q) (planeComplex t.p),
    EuclideanGeometry.angle_comm (planeComplex t.p) (planeComplex t.r) (planeComplex t.q)]
  linarith only [sum]

end RegularPolygonTiling
