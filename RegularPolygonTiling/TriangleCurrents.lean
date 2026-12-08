module

public import RegularPolygonTiling.LineCurrents
public import RegularPolygonTiling.StarCorner
public import RegularPolygonTiling.TileImages

@[expose] public section
noncomputable section
open scoped Classical
namespace RegularPolygonTiling.ConjugateTiling
open Fan CornerWinding MismatchRouting Set

/-- The transformation respects the affine parameter line as a set,
although an intermediate parameter may cease to lie between 0 and 1. -/
private def usable (φ : Point→Point) (L : Set Point) : Prop :=
  ∃ a b : Point, a≠b ∧ carrier a b=L ∧ ∀ t : ℝ,
    φ (AffineMap.lineMap a b t)∈line[ℝ,φ a,φ b]

private def pull (φ : Point→Point) (o a b : Point) : ℝ :=
  if usable φ (carrier a b) then increment o (φ a) (φ b) else 0

private theorem affine_det (a b u : Point) (h : u∈line[ℝ,a,b]) : det (b-a) (u-a)=0 := by
  obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [← eq,AffineMap.lineMap_apply_module']
  dsimp [det]; ring

private theorem pull_potential (φ : Point→Point) (inj : Function.Injective φ) (o : Point)
    (θ c : ℝ) : ∃ ψ : ℝ→ℝ, ∀ a b : Point,a≠b → lineNormal θ a=c → lineNormal θ b=c →
      pull φ o a b=ψ (dot (ray θ) b)-ψ (dot (ray θ) a) := by
  classical
  let f := lineNormal θ
  let L := {w : Point | f w=c}
  let F := polarChart θ c
  by_cases ok : usable φ L
  · obtain ⟨x,y,xy,cl,line⟩ := ok
    have ends := ends_carrier x y
    rw [cl] at ends
    have ax : F.axis y-F.axis x≠0 := by
      intro zero; exact xy (F.inj_on_line ends.1 ends.2 (sub_eq_zero.mp zero).symm)
    have inLine (w : Point) (fw : f w=c) : det (φ y-φ x) (φ w-φ x)=0 := by
      have diff := F.scale ends.1 ends.2 fw ax
      let u := (F.axis w-F.axis x)/(F.axis y-F.axis x)
      have eq : AffineMap.lineMap x y u=w := by rw [AffineMap.lineMap_apply_module',← diff]; abel
      exact affine_det _ _ _ (eq ▸ line u)
    obtain ⟨P,hP⟩ := line_potential o (φ x) (φ y) (inj.ne xy)
    let ψ (v : ℝ) := if h : ∃ w : Point, f w=c ∧ F.axis w=v then P (φ h.choose) else 0
    have lift (w : Point) (fw : f w=c) : ψ (F.axis w)=P (φ w) := by
      have h : ∃ u : Point, f u=c ∧ F.axis u=F.axis w := ⟨w,fw,rfl⟩
      dsimp only [ψ]; rw [dif_pos h,F.inj_on_line h.choose_spec.1 fw h.choose_spec.2]
    refine ⟨ψ,fun a b ne fa fb => ?_⟩
    have eq := carrier_chart a b ne θ c fa fb
    have ok' : usable φ (carrier a b) := by rw [eq]; exact ⟨x,y,xy,cl,line⟩
    rw [pull,if_pos ok']
    change _=ψ (F.axis b)-ψ (F.axis a)
    rw [lift b fb,lift a fa]
    exact hP _ _ (inLine a fa) (inLine b fb)
  · refine ⟨fun _ => 0,fun a b ne fa fb => ?_⟩
    have eq := carrier_chart a b ne θ c fa fb
    have bad : ¬usable φ (carrier a b) := by rw [eq]; exact ok
    simp only [pull,if_neg bad,sub_zero]

private theorem edge_pull (φ : Point→Point) (o : Point) (t : Triangle) (nd : t.nondegenerate)
    (line : ∀ x y z,IsTileEdge t x y z → ∀ u : ℝ,φ (AffineMap.lineMap x y u)∈line[ℝ,φ x,φ y]) :
    current (pull φ o) t=orientation t*
      (increment o (φ t.p) (φ t.q)+increment o (φ t.q) (φ t.r)+increment o (φ t.r) (φ t.p)) := by
  have on (x y z : Point) (e : IsTileEdge t x y z) : usable φ (carrier x y) := by
    have ne : x≠y := by
      intro eq
      have bad := RadialFans.edge_det e nd
      rw [eq,sub_self] at bad; simp [det] at bad
    exact ⟨x,y,ne,rfl,line x y z e⟩
  have p := on t.p t.q t.r (List.Perm.refl _)
  have q := on t.q t.r t.p ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  have r := on t.r t.p t.q ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  simp only [current,pull,if_pos p,if_pos q,if_pos r]

/-- The oriented angular currents of the transformed true tiles sum to
the angular current of the transformed polygon boundary. The reference
centre fan removes all its radial edges by telescoping. -/
theorem transformed_current_eq (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (j : ℕ) (φ : Point→Point) (spec : TileImageSpec k d j φ) (o : Point) :
    (∑ i,current (increment o) (imageTriangle φ (d.pieces i)))=
      ∑ h : Fin k.sides,increment o (φ (vertex k.sides h.val)) (φ (vertex k.sides (h.val+1))) := by
  let n := k.sides
  let D : RealDissection n := ⟨d.prototype,d.nd,d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  let S : RealDissection n := ⟨sectorPrototype n,sectorPrototype_nondegenerate n hn,n,by omega,
    sectorTile n,(sectorFan_tiles n hn).1,(sectorFan_tiles n hn).2.1,(sectorFan_tiles n hn).2.2⟩
  have dp : 0 < k.denominator := by
    by_contra! zero
    have bad := d.angles
    have pos := angle_pos d.prototype d.nd
    simp [Triangle.angles,Key.angles,Key.rationals,Nat.eq_zero_of_le_zero zero] at bad
    linarith [bad.1]
  have original (i : Fin d.count) : current (increment o) (imageTriangle φ (d.pieces i))=
      current (pull φ o) (D.pieces i) := by
    rw [edge_pull φ o _ (EdgeIndex.nd D i) (spec.collinear i)]
    have prod := spec.tileSign i
    have eq : orientation (imageTriangle φ (d.pieces i))=orientation (d.pieces i) := by
      rcases mul_pos_iff.mp prod with ⟨a,b⟩|⟨a,b⟩
      · simp only [orientation,if_pos a,if_pos b]
      · simp only [orientation,if_neg a.not_gt,if_neg b.not_gt]
    exact congrArg (fun v : ℝ => v*(increment o (φ (d.pieces i).p) (φ (d.pieces i).q)+
      increment o (φ (d.pieces i).q) (φ (d.pieces i).r)+increment o (φ (d.pieces i).r) (φ (d.pieces i).p))) eq
  let z (i : ℕ) := φ (vertex n i)
  have target (i : Fin n) : current (pull φ o) (S.pieces i)=
      increment o (φ 0) (z i.val)+increment o (z i.val) (z (i.val+1))+increment o (z (i.val+1)) (φ 0) := by
    rw [edge_pull φ o _ (EdgeIndex.nd S i) (spec.fanLine hn dp i)]
    have pos : 0 < (S.pieces i).cross := by
      change 0 < det (vertex n i.val - 0) (vertex n (i.val+1) - 0)
      simp only [sub_zero,vertex,det_ray,start_succ,add_sub_cancel_left]
      obtain ⟨hp,lt,_⟩ := step_bounds n hn
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) lt
    simp only [orientation,if_pos pos,one_mul]
    rfl
  calc
    _ = ∑ i,current (pull φ o) (D.pieces i) := Finset.sum_congr rfl (fun i _ => original i)
    _ = ∑ i,current (pull φ o) (S.pieces i) := dissection_current_eq D S _ (pull_potential φ spec.injective o)
    _ = _ := (Finset.sum_congr rfl (fun i _ => target i)).trans
      (fan_telescope n o (φ 0) z (congrArg φ (vertex_wrap hn)))

end RegularPolygonTiling.ConjugateTiling
