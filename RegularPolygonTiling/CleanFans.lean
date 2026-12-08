module

public import RegularPolygonTiling.CleanLabels
public import RegularPolygonTiling.LineFrames

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Label Fan RadialFans Set

private theorem rotate_edge {t : Triangle} {a b c : Point} (e : IsTileEdge t a b c) :
    IsTileEdge t b c a :=
  ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)).trans e

theorem apex_ray {t : Triangle} (nd : t.nondegenerate) {x y z : Point}
    (edge : IsTileEdge t x y z) (base a : ℝ) (ap : 0 < a)
    (out : y=x+a • ray base ∨ y=x+a • ray (base+Real.pi))
    (hy : 0 ≤ det (ray base) (z-x)) :
    ∃ h b : ℝ, base < h ∧ h < base+Real.pi ∧ 0 < b ∧ z=x+b • ray h := by
  have non := RadialFans.edge_det edge nd
  have zx : z-x≠0 := by intro e; rw [e] at non; simp [det] at non
  obtain ⟨h,⟨lb,ub⟩,b,bp,eq⟩ := RadialFans.half_plane_direction base (z-x) zx hy
  have ze : z=x+b • ray h := by rw [← eq]; abel
  have different (u : ℝ) (e : h=u) (ends : u=base ∨ u=base+Real.pi) : False := by
    subst h; apply non
    rcases ends with rfl|rfl <;> rcases out with ey|ey <;>
      rw [ey,ze,add_sub_cancel_left,add_sub_cancel_left] <;>
      dsimp [det,ray] <;> (try simp only [Real.cos_add_pi,Real.sin_add_pi]) <;> ring
  exact ⟨h,b,lt_of_le_of_ne lb (fun e => different base e.symm (Or.inl rfl)),
    lt_of_le_of_ne ub (fun e => different _ e (Or.inr rfl)),bp,ze⟩

theorem all_vertex_edge (t : Triangle) (x : Point) (h : x∈t.vertices) :
    ∃ u v, IsTileEdge t x u v := by
  simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,List.Perm.refl _⟩
  · exact ⟨_,_,rotate_edge (List.Perm.refl _)⟩
  · exact ⟨_,_,rotate_edge (rotate_edge (List.Perm.refl _))⟩

/-- The three angular sectors at a normal half-turn glue along exactly their
two interior rays. The left boundary tile is read toward x, and the right
boundary tile away from x. -/
theorem clean_half_turn {n : ℕ} (d : RealDissection n) (swap : Bool) (x : Point)
    (counts : (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).q=1 ∧
      (vertexCounts d.pieces x).r=1)
    (clean : ¬SharedMismatch d swap x) (base : ℝ)
    (conf : ∀ i, x∈(d.pieces i).vertices → ∀ y∈(d.pieces i).vertices, 0 ≤ det (ray base) (y-x))
    (i j : Fin d.count) (diff : i≠j) (s t : Supported) (left right z w : Point)
    (sread : Reads (d.pieces i) swap s left x z) (tread : Reads (d.pieces j) swap t x right w)
    (outerL : ∃ a : ℝ, 0 < a ∧ left=x+a • ray (base+Real.pi))
    (outerR : ∃ b : ℝ, 0 < b ∧ right=x+b • ray base) :
    ∃ mid, Fits s t mid := by
  have ns := EdgeIndex.nd d i
  have nt := EdgeIndex.nd d j
  have se : IsTileEdge (d.pieces i) x left z := (List.Perm.swap _ _ _).trans sread.edge
  have te := tread.edge
  have vs (v : Point) (hv : v ∈ [x,left,z]) : v ∈ (d.pieces i).vertices := by
    simpa [Triangle.vertices] using se.mem_iff.mp hv
  have vt (v : Point) (hv : v ∈ [x,right,w]) : v ∈ (d.pieces j).vertices := by
    simpa [Triangle.vertices] using te.mem_iff.mp hv
  obtain ⟨a,ap,la⟩ := outerL
  obtain ⟨b,bp,rb⟩ := outerR
  obtain ⟨h,u,lH,hH,up,zu⟩ := apex_ray ns se base a ap (Or.inr la) (conf i (vs x (by simp)) z (vs z (by simp)))
  obtain ⟨l,v,lL,hL,vp,wv⟩ := apex_ray nt te base b bp (Or.inl rb) (conf j (vt x (by simp)) w (vt w (by simp)))
  have S : SectorAt (d.pieces i) x h (base+Real.pi) := ⟨u,a,up,ap,by
    rw [← zu,← la]; exact rotate_edge sread.edge⟩
  have T : SectorAt (d.pieces j) x base l := ⟨b,v,bp,vp,by rwa [← rb,← wv]⟩
  have st : s.right≠t.left := by
    intro e
    obtain ⟨k,_,unique⟩ := one_at d.pieces swap x counts s.right
    exact diff ((unique i sread.right).trans (unique j (e.symm ▸ tread.left)).symm)
  obtain ⟨c,cs,ct⟩ := (by decide : ∀ a b : Label, ∃ c, c≠a ∧ c≠b) s.right t.left
  obtain ⟨k,kx,_⟩ := one_at d.pieces swap x counts c
  have ik : i≠k := by
    rintro rfl
    exact cs (labelPoint_injective _ ns swap (kx.trans sread.right.symm))
  have jk : j≠k := by
    rintro rfl
    exact ct (labelPoint_injective _ nt swap (kx.trans tread.left.symm))
  have nk := EdgeIndex.nd d k
  have kV : x∈(d.pieces k).vertices := kx ▸ labelPoint_mem _ swap c
  obtain ⟨y,y',edge⟩ := all_vertex_edge _ _ kV
  have km (v : Point) (hv : v ∈ [x,y,y']) : v ∈ (d.pieces k).vertices := by
    simpa [Triangle.vertices] using edge.mem_iff.mp hv
  obtain ⟨L,H,sL,LH,Hs,wide,⟨K⟩⟩ := tile_sector nk edge base
    (conf k kV y (km y (by simp))) (conf k kV y' (km y' (by simp)))
  obtain ⟨mid,code⟩ := read_exists (d.pieces k) swap (rotate_edge
    ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans K.corners))
  have mc : mid.apex=c := labelPoint_injective _ nk swap (code.apex.trans kx.symm)
  have angle (i : Fin d.count) (a : Label) (ax : labelPoint (d.pieces i) swap a=x)
      {lo hi : ℝ} (sector : SectorAt (d.pieces i) x lo hi) (lb : 0 ≤ hi-lo) (ub : hi-lo ≤ Real.pi) :
      hi-lo=Real.pi*labelAngle d.prototype swap a := by
    have eq := (angle_of_rays x lo hi sector.a sector.b sector.ha sector.hb ⟨lb,ub⟩).symm.trans
      (point_angle _ _ (d.congruent i) swap a sector.corners ax (EdgeIndex.nd d i))
    exact (div_eq_iff Real.pi_ne_zero).mp eq |> (fun r => r.trans (mul_comm _ _))
  have aS := angle i s.right sread.right S (by linarith) (by linarith)
  have aT := angle j t.left tread.left T (by linarith) (by linarith)
  have aK := angle k c kx K (by linarith) wide.le
  have su := label_sum d.prototype d.nd swap t.left c s.right ct.symm cs st.symm
  have total : (l-base)+(H-L)+((base+Real.pi)-h)=(base+Real.pi)-base := by
    linear_combination aT+aK+aS+Real.pi*su
  obtain ⟨touchT,touchS⟩ := three_fan nt nk ns (d.disjoint j k jk) (d.disjoint k i ik.symm)
    T K S ⟨sL,hH.le,Hs⟩ ⟨lL,LH,hH⟩ ⟨by linarith,wide,by linarith⟩ total
  have distinct : ∀ a : Supported, a.left≠a.apex ∧ a.right≠a.apex := by decide
  refine ⟨mid,st,by rw [mc]; exact cs.symm,by rw [mc]; exact ct.symm,?_,?_⟩
  · apply matched d swap x clean i k s.right s.apex mid.apex mid.left
      (distinct s).2 (distinct mid).1.symm sread.right code.apex h u K.b up K.hb
    · exact sread.apex.trans zu
    · simpa only [touchS] using code.left
  · apply matched d swap x clean j k t.left t.apex mid.apex mid.right
      (distinct t).1 (distinct mid).2.symm tread.left code.apex l v K.a vp K.ha
    · exact tread.apex.trans wv
    · simpa only [← touchT] using code.right


private theorem leaves_reads (t : Triangle) (sw : Bool) {l : Label} {x y : Point}
    (h : Leaves t l x y) : ∃ s z, Reads t sw s x y z ∧ s.apex=tagOf sw l := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases l <;> cases sw
  all_goals first | exact ⟨.ABC,_,⟨rfl,rfl,rfl⟩,rfl⟩ | exact ⟨.ACB,_,⟨rfl,rfl,rfl⟩,rfl⟩ |
    exact ⟨.BAC,_,⟨rfl,rfl,rfl⟩,rfl⟩ | exact ⟨.BCA,_,⟨rfl,rfl,rfl⟩,rfl⟩ |
    exact ⟨.CAB,_,⟨rfl,rfl,rfl⟩,rfl⟩ | exact ⟨.CBA,_,⟨rfl,rfl,rfl⟩,rfl⟩

private theorem Leaves.symm {t : Triangle} {l : Label} {x y : Point} (h : Leaves t l x y) :
    Leaves t l y x := by
  rcases h with h|h
  · exact Or.inr h
  · exact Or.inl h

/-- A single passing tile puts every actual corner at x in the remaining
closed half-plane, including its two exterior boundary rays. -/
private theorem passing_half {n : ℕ} (d : RealDissection n) (x : Point)
    (pass : (passingTiles d x).Nonempty) (vertex : ∃ i,x∈(d.pieces i).vertices) :
    ∃ base : ℝ, ∀ i, x∈(d.pieces i).vertices → ∀ y∈(d.pieces i).vertices,
      0 ≤ det (ray base) (y-x) := by
  classical
  obtain ⟨p,pm⟩ := pass
  obtain ⟨px,pnv⟩ := (Finset.mem_filter.mp pm).2
  obtain ⟨i,ix⟩ := vertex
  have pi : p≠i := by rintro rfl; exact pnv ix
  let P := (d.pieces p).region
  let I := (d.pieces i).region
  have cvP : Convex ℝ P := convex_convexHull _ _
  have cvI : Convex ℝ I := convex_convexHull _ _
  obtain ⟨g,b,gs,gt⟩ := geometric_hahn_banach_open_open cvP.interior isOpen_interior
    cvI.interior isOpen_interior (d.disjoint p i pi)
  have le {z : Point} (hz : z∈P) : g z ≤ b := by
    apply closure_minimal (fun w (hw : w∈interior P) => (gs w hw).le) (isClosed_Iic.preimage g.continuous)
    simpa [cvP.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside _ (EdgeIndex.nd d p))] using subset_closure hz
  have ge {z : Point} (hz : z∈I) : b ≤ g z := by
    apply closure_minimal (fun w (hw : w∈interior I) => (gt w hw).le) (isClosed_Ici.preimage g.continuous)
    simpa [cvI.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside _ (EdgeIndex.nd d i))] using subset_closure hz
  have eq : g x=b := le_antisymm (le px) (ge (subset_convexHull ℝ _ ix))
  have nz : g.toLinearMap≠0 := by
    intro ze
    have zero (w : Point) : g w=0 := congrArg (fun f : Point →ₗ[ℝ] ℝ => f w) ze
    obtain ⟨w,wi⟩ := nonempty_inside _ (EdgeIndex.nd d p)
    have l := gs w wi
    rw [zero] at l eq; linarith
  obtain ⟨u,v,z,edge,inside,fu,fv⟩ := face_through_nonvertex _ (EdgeIndex.nd d p)
    g.toLinearMap nz b (fun _ h => le h) x px eq pnv
  have uv : u≠v := by
    intro same
    have z := RadialFans.edge_det edge (EdgeIndex.nd d p)
    rw [same,sub_self] at z; simpa [det] using z
  have ve := edge_mem_vertices edge
  let U : Point := (g (0,1),-g (1,0))
  have un : U≠0 := by
    intro e
    have e₁ := congrArg Prod.fst e; have e₂ := congrArg Prod.snd e
    change g (0,1)=0 at e₁; change -g (1,0)=0 at e₂
    exact nz (lin_zero _ (by change g (1,0)=0; linarith) e₁)
  obtain ⟨a,L,Lp,dir⟩ := LocalAngles.polar U un
  have axis (w : Point) : g w=L*det (ray a) w := by
    calc
      g w = det U w := by
        change g.toLinearMap w = _
        rw [lin_expand g.toLinearMap w]
        dsimp [det,U]
        ring
      _ = _ := by rw [dir]; dsimp [det]; ring
  refine ⟨a,?_⟩
  intro j jx y jy
  have pj : p≠j := by rintro rfl; exact pnv jx
  have lower := opposite_support _ _ (EdgeIndex.nd d p) (EdgeIndex.nd d j) (d.disjoint p j pj)
    g.toLinearMap nz b (fun _ h => le h) u v x uv
    (ve u (by simp)) (ve v (by simp))
    fu fv inside (subset_convexHull ℝ _ jx) y (subset_convexHull ℝ _ jy)
  apply nonneg_of_mul_nonneg_right _ Lp
  rw [← axis,map_sub,eq]
  exact sub_nonneg.mpr lower

private theorem ray_neg (a : ℝ) : ray (a+Real.pi) = -ray a := by
  ext <;> simp [ray,Real.cos_add_pi,Real.sin_add_pi]

/-- A marked/unmarked switch across the passing line generates a matched
pair of opposite marked statuses along some interior ray of the fan. -/
theorem normal_switch_shared {n : ℕ} (d : RealDissection n) (sw : Bool) (x : Point)
    (ab : (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).q)
    (ac : (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).r)
    (switch : SideSwitch d sw x) : SharedMismatch d sw x := by
  classical
  by_contra clean
  obtain ⟨pass,i,j,l,k,y,z,r,ltag,ktag,iy,jz,rp,opp⟩ := switch
  obtain ⟨s,w,sread,sc⟩ := leaves_reads _ sw iy
  obtain ⟨t,w',tread,tc⟩ := leaves_reads _ sw jz
  have xI : x∈(d.pieces i).vertices := sread.left ▸ labelPoint_mem _ sw s.left
  have xJ : x∈(d.pieces j).vertices := tread.left ▸ labelPoint_mem _ sw t.left
  have yI : y∈(d.pieces i).vertices := sread.right ▸ labelPoint_mem _ sw s.right
  have zJ : z∈(d.pieces j).vertices := tread.right ▸ labelPoint_mem _ sw t.right
  have counts := normal_junction_counts d x ⟨i,xI⟩ pass ab ac
  obtain ⟨base,conf⟩ := passing_half d x pass ⟨i,xI⟩
  have yd := conf i xI y yI
  have zd := conf j xJ z zJ
  have detzero : det (ray base) (y-x)=0 := by
    rw [opp] at zd
    have mul : det (ray base) ((-r) • (y-x))=(-r)*det (ray base) (y-x) := by dsimp [det]; ring
    rw [mul] at zd
    by_contra! ne
    exact (not_lt_of_ge zd) (mul_neg_of_neg_of_pos (by linarith : -r < 0) (lt_of_le_of_ne yd ne.symm))
  have yn : y-x≠0 := by
    intro non
    have h := RadialFans.edge_det sread.edge (EdgeIndex.nd d i)
    rw [non] at h; simpa [det] using h
  obtain ⟨θ,⟨lb,ub⟩,a,ap,yvec⟩ := half_plane_direction base (y-x) yn yd
  have endray : θ=base ∨ θ=base+Real.pi := by
    by_contra! ne
    have ang : 0 < θ-base ∧ θ-base < Real.pi := ⟨by linarith [lt_of_le_of_ne lb ne.1.symm],
      by linarith [lt_of_le_of_ne ub ne.2]⟩
    have id : det (ray base) (y-x)=a*Real.sin (θ-base) := by rw [yvec,← det_ray]; dsimp [det]; ring
    exact (mul_pos ap (Real.sin_pos_of_pos_of_lt_pi ang.1 ang.2)).ne' (id.symm.trans detzero)
  have diff : i≠j := by
    rintro rfl
    have ix : s.left=t.left := labelPoint_injective _ (EdgeIndex.nd d i) sw (sread.left.trans tread.left.symm)
    have ne : s.right≠t.right := by
      intro h
      have hpoint : y=z := sread.right.symm.trans ((congrArg (labelPoint (d.pieces i) sw) h).trans tread.right)
      rw [← hpoint] at opp
      have : (1+r) • (y-x)=0 := by
        rw [add_smul,one_smul]
        calc
          (y-x)+r • (y-x)=(-r) • (y-x)+r • (y-x) := congrArg (fun v : Point => v+r • (y-x)) opp
          _ = 0 := by rw [neg_smul,neg_add_cancel]
      exact yn ((smul_eq_zero.mp this).resolve_left (by linarith))
    have find : ∀ s t : Supported, s.left=t.left → s.right≠t.right → s.apex=t.right := by decide
    have zz : w=z := sread.apex.symm.trans ((congrArg (labelPoint (d.pieces i) sw) (find s t ix ne)).trans tread.right)
    have dz := RadialFans.edge_det sread.edge (EdgeIndex.nd d i)
    rw [zz,opp] at dz
    apply dz; dsimp [det]; ring
  have zv : z=x+(-r) • (y-x) := by rw [← opp]; abel
  have yes (a : Supported) : (marked a.left a.right=true ↔ a.apex=A) := by cases a <;> decide
  have wrong (u v m : Supported) (uA : u.apex=A) (vA : v.apex≠A) (fit : Fits u v m) : False :=
    vA ((yes v).mp (by rw [← mismatch_at_normal u v m fit]; exact (yes u).mpr uA))
  rcases endray with e|e
  · rw [e] at yvec
    have yout : y=x+a • ray base := by rw [← yvec]; abel
    have zout : z=x+(r*a) • ray (base+Real.pi) := by
      simp only [zv,yvec,smul_smul,neg_mul,neg_smul,ray_neg,smul_neg]
    obtain ⟨rev,Z,read,iTag⟩ := leaves_reads _ sw jz.symm
    obtain ⟨m,fit⟩ := clean_half_turn d sw x counts clean base conf j i diff.symm rev s z y Z w
      read sread ⟨_,mul_pos rp ap,zout⟩ ⟨_,ap,yout⟩
    exact ktag (iTag.symm.trans ((yes rev).mp (by
      rw [mismatch_at_normal rev s m fit]
      exact (yes s).mpr (sc.trans ltag))))
  · rw [e,ray_neg,smul_neg] at yvec
    have yout : y=x+a • ray (base+Real.pi) := by rw [ray_neg,smul_neg,← yvec]; abel
    have zout : z=x+(r*a) • ray base := by
      simp only [zv,yvec,smul_neg,smul_smul,neg_mul,neg_smul,neg_neg]
    obtain ⟨rev,Y,read,iTag⟩ := leaves_reads _ sw iy.symm
    obtain ⟨m,fit⟩ := clean_half_turn d sw x counts clean base conf i j diff rev t y z Y w'
      read tread ⟨_,ap,yout⟩ ⟨_,mul_pos rp ap,zout⟩
    exact wrong rev t m (iTag.trans ltag) (fun eq => ktag (tc.symm.trans eq)) fit


/-- A junction strictly between the two polygon vertices sees exactly a
half-turn. The outward normal witnesses that it lies on the boundary. -/
private theorem side_flat {n : ℕ} (d : RealDissection n) (hn : 3 ≤ n) (k : Fin n)
    (r : ℝ) (lo : 0 < r) (hi : r < 1) :
    LocalAngles.angularMeasure (polygon n)
      (AffineMap.lineMap (vertex n k.val) (vertex n (k.val+1)) r)=ENNReal.ofReal Real.pi := by
  let A := vertex n k.val
  let B := vertex n (k.val+1)
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap A B
  let x := L r
  let norm := normal n k.val
  let f := dot norm
  have ex := polygonSide_exposed n hn k
  have hab := (polygonSide_chord n hn k).1
  have seg : x∈openSegment ℝ A B := by rw [openSegment_eq_image_lineMap]; exact ⟨r,⟨lo,hi⟩,rfl⟩
  have face := openSegment_subset_segment ℝ A B seg
  rw [← ex.2.2] at face
  have cap : f x=Real.cos (halfStep n) := face.2
  have bd : x∉interior (polygon n) := by
    intro ins
    let path : ℝ → Point := fun t => x+t • norm
    have cont : Continuous path := by dsimp [path]; fun_prop
    have hz : (0:ℝ) ∈ path ⁻¹' interior (polygon n) := by simpa [path] using ins
    obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp ((isOpen_interior.preimage cont).mem_nhds hz)
    have em : ε/2∈Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith
    have lim := ex.2.1 (path (ε/2)) (interior_subset (inside em))
    have unit : f norm=1 := by simp [f,norm,normal]
    change f (x+(ε/2) • norm) ≤ _ at lim
    rw [map_add,map_smul,smul_eq_mul,unit,mul_one,cap] at lim; linarith
  have cl : IsClosed (polygon n) := by rw [polygon_eq]; exact (finite_range _).isClosed_convexHull ℝ
  let i : Fin d.count := ⟨0,d.positive⟩
  have sub : (d.pieces i).region⊆polygon n := by
    rw [← d.covers]
    exact subset_iUnion (fun j => (d.pieces j).region) i
  have ia := (nonempty_inside _ (EdgeIndex.nd d i)).mono (interior_mono sub)
  have ha := left_mem_segment ℝ A B
  have hb := right_mem_segment ℝ A B
  rw [← ex.2.2] at ha hb
  have ne : A≠x := by
    intro e
    have ez : L 0=L r := by simpa [L,x] using e
    exact lo.ne ((AffineMap.lineMap_injective ℝ hab) ez)
  exact LocalAngles.angularMeasure_flat cl (convex_convexHull _ _) ia x A B ha.1 hb.1 ne seg bd

/-- Two consecutive supported triangles on a polygon edge fit a third
triangle at every uncharged noncorner junction. -/
theorem clean_side_join {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n) (sw : Bool)
    (k : Fin n) (i j : Fin d.count) (s t : Supported) (zi zj : Point) (a r b : ℝ)
    (ha : 0 ≤ a) (ar : a < r) (rb : r < b) (hb : b ≤ 1) (diff : i≠j)
    (sread : Reads (d.pieces i) sw s
      (AffineMap.lineMap (vertex n k.val) (vertex n (k.val+1)) a)
      (AffineMap.lineMap (vertex n k.val) (vertex n (k.val+1)) r) zi)
    (tread : Reads (d.pieces j) sw t
      (AffineMap.lineMap (vertex n k.val) (vertex n (k.val+1)) r)
      (AffineMap.lineMap (vertex n k.val) (vertex n (k.val+1)) b) zj)
    (paired : ∀ x∈tilingVertices n d.pieces, (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).q)
    (D : Finset Point)
    (others : ∀ x∈tilingVertices n d.pieces, x∉polygonCorners n → x∉D →
      (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).r) :
    let x := AffineMap.lineMap (vertex n k.val) (vertex n (k.val+1)) r
    (x∈tilingVertices n d.pieces ∧ (x∈D ∨ SharedMismatch d sw x)) ∨ ∃ m,Fits s t m := by
  classical
  let A := vertex n k.val
  let B := vertex n (k.val+1)
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap A B
  let x := L r
  change (_ ∧ (x∈D ∨ SharedMismatch d sw x)) ∨ _
  have tileX : x∈(d.pieces i).vertices := by
    have atX : labelPoint (d.pieces i) sw s.right = x := sread.right
    rw [← atX]
    exact labelPoint_mem _ sw s.right
  have vx := actual_vertex d tileX
  by_cases exc : x∈D
  · exact Or.inl ⟨vx,Or.inl exc⟩
  by_cases source : SharedMismatch d sw x
  · exact Or.inl ⟨vx,Or.inr source⟩
  right
  have rpos := lt_of_le_of_lt ha ar
  have rlt := lt_of_lt_of_le rb hb
  have flat := side_flat d hn.1 k r rpos rlt
  change LocalAngles.angularMeasure (polygon n) x=_ at flat
  have nc : x∉polygonCorners n := by
    intro isCorner
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp isCorner
    have cornerMeasure := LocalAngles.polygon_corner n hn.1 u
    rw [eq,flat] at cornerMeasure
    have nn : (3:ℝ) ≤ n := by exact_mod_cast hn.1
    have nz : 0 < (n:ℝ) := by linarith
    have nnang : 0 ≤ 1-2/(n:ℝ) := sub_nonneg.mpr ((div_le_iff₀ nz).mpr (by linarith))
    have same := congrArg ENNReal.toReal cornerMeasure
    rw [ENNReal.toReal_ofReal Real.pi_pos.le,ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le nnang)] at same
    nlinarith [mul_pos Real.pi_pos (by positivity : 0 < 2/(n:ℝ))]
  have ab := paired x vx
  have ac := others x vx nc exc
  let m := (vertexCounts d.pieces x).p
  have lo : 0 < m := by
    have h := counts_present d x ⟨i,tileX⟩
    rwa [← ab,← ac,or_self,or_self] at h
  have wt : (vertexCounts d.pieces x).realWeight d.prototype=(m:ℝ) := by
    unfold Counts.realWeight
    rw [← ab,← ac]
    linear_combination (m:ℝ)*(triangle_angle_sum d.prototype d.nd)
  obtain ⟨rem,eq⟩ := real_weight_remainder d x
  rw [flat,ENNReal.toReal_ofReal Real.pi_pos.le,wt] at eq
  have sum : (1:ℝ)=(m:ℝ)+rem :=
    mul_left_cancel₀ Real.pi_ne_zero (by simpa using eq)
  have sumNat : 1=m+rem := by exact_mod_cast sum
  have one : m=1 := by omega
  have counts : (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).q=1 ∧
      (vertexCounts d.pieces x).r=1 := ⟨one,ab.symm.trans one,ac.symm.trans one⟩
  let h := halfStep n
  let angle := start n k.val
  let base := angle+h+Real.pi/2
  let len := 2*Real.sin h
  obtain ⟨hp,step,_⟩ := step_bounds n hn.1
  have lenPos : 0 < len := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hp (by dsimp [h]; linarith))
  have chord : B-A=len • ray base := by
    have eq := LocalAngles.ray_mid_chord (angle+h) h
    simpa only [B,A,len,base,show (angle+h)-h=angle by ring,show (angle+h)+h=angle+2*h by ring,
      vertex,start_succ,angle,h] using eq
  have delta (u v : ℝ) : L u-L v=(u-v) • (B-A) := by
    dsimp [L]
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
    apply Prod.ext <;> dsimp <;> ring
  have rays (u : ℝ) : L u=x+((u-r)*len) • ray base := by
    have eq := delta u r
    rw [chord,smul_smul] at eq
    rw [← eq]; dsimp only [x]; abel
  have ex := polygonSide_exposed n hn.1 k
  have atSide : x∈segment ℝ A B := by rw [segment_eq_image_lineMap]; exact ⟨r,⟨rpos.le,rlt.le⟩,rfl⟩
  rw [← ex.2.2] at atSide
  have conf (u : Fin d.count) (_ : x∈(d.pieces u).vertices) (y : Point) (hy : y∈(d.pieces u).vertices) :
      0 ≤ det (ray base) (y-x) := by
    have sub : (d.pieces u).region⊆polygon n := by
      rw [← d.covers]
      exact subset_iUnion (fun j => (d.pieces j).region) u
    have lim := ex.2.1 y (sub (subset_convexHull ℝ _ hy))
    have id : det (ray base) (y-x)=-(dot (normal n k.val) (y-x)) := by
      dsimp [base,angle,h,normal,det,dot,ray]
      rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]; ring
    rw [id,map_sub,atSide.2]; linarith
  apply clean_half_turn d sw x counts source base conf i j diff s t (L a) (L b) zi zj sread tread
  · refine ⟨(r-a)*len,mul_pos (sub_pos.mpr ar) lenPos,?_⟩
    rw [rays a,ray_neg,smul_neg,← neg_smul,← neg_mul,neg_sub]
  · exact ⟨_,mul_pos (sub_pos.mpr rb) lenPos,rays b⟩

end RegularPolygonTiling.MismatchRouting
