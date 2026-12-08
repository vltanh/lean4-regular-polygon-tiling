module

public import RegularPolygonTiling.CleanLabels
public import RegularPolygonTiling.RadialFans
public import RegularPolygonTiling.CutCoordinates
public import RegularPolygonTiling.PolygonCornerAngle

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Label Fan RadialFans Set LocalAngles MeasureTheory

private theorem span_bound {K : Set Point} (cv : Convex ℝ K) {x : Point} {a b : ℝ}
    (ab : a < b) (narrow : b-a < Real.pi) (ha : (a : Direction)∈directions K x)
    (hb : (b : Direction)∈directions K x) :
    ENNReal.ofReal (b-a) ≤ angularMeasure K x := by
  obtain ⟨hx,l,lp,hl⟩ := ha
  obtain ⟨_,h,hp,hh⟩ := hb
  let W : Triangle := ⟨x,x+l • ray a,x+h • ray b⟩
  have sec : SectorAt W x a b := ⟨l,h,lp,hp,List.Perm.refl _⟩
  have sub : W.region ⊆ K := by
    apply convexHull_min _ cv
    intro v hv
    change v∈({x,x+l • ray a,x+h • ray b} : Set Point) at hv
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · exact hx
    · exact hl
    · exact hh
  rw [← angularMeasure_sector sec ab narrow]
  apply measure_mono
  rintro v ⟨h0,r,rp,hr⟩
  exact ⟨sub h0,r,rp,sub hr⟩

/-- A strict angular gap would give an inscribed triangle subtending more
angle than the entire polygon does at this corner. -/
private theorem no_gap {K : Set Point} (cv : Convex ℝ K) {x : Point} {a b c d : ℝ}
    (ab : a < b) (cd : c < d) (w : d-a ≤ Real.pi) (bc : b ≤ c)
    (mass : angularMeasure K x=ENNReal.ofReal ((b-a)+(d-c)))
    (ha : (a : Direction)∈directions K x) (hb : (b : Direction)∈directions K x)
    (hc : (c : Direction)∈directions K x) (hd : (d : Direction)∈directions K x) : b=c := by
  by_contra ne
  have gap := lt_of_le_of_ne bc ne
  let eps := min (min (b-a) (d-c)) (c-b)/4
  have ep : 0 < eps := div_pos (lt_min (lt_min (sub_pos.mpr ab) (sub_pos.mpr cd)) (sub_pos.mpr gap)) (by norm_num)
  have e1 : 4*eps ≤ b-a := by dsimp [eps]; linarith [min_le_left (min (b-a) (d-c)) (c-b),min_le_left (b-a) (d-c)]
  have e2 : 4*eps ≤ d-c := by dsimp [eps]; linarith [min_le_left (min (b-a) (d-c)) (c-b),min_le_right (b-a) (d-c)]
  have e3 : 4*eps ≤ c-b := by dsimp [eps]; linarith [min_le_right (min (b-a) (d-c)) (c-b)]
  have u := between_rays K cv x a (a+eps) b (by linarith) (by linarith) (by linarith) ha hb
  have v := between_rays K cv x c (d-eps) d (by linarith) (by linarith) (by linarith) hc hd
  have bound := span_bound cv (show a+eps < d-eps by linarith) (by linarith) u v
  rw [mass] at bound
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ (b-a)+(d-c))).mp bound
  linarith

private theorem sector_ends {n} (d : RealDissection n) {i : Fin d.count} {x : Point} {a b : ℝ}
    (S : SectorAt (d.pieces i) x a b) :
    (a : Direction)∈directions (polygon n) x ∧ (b : Direction)∈directions (polygon n) x := by
  have sub : (d.pieces i).region⊆polygon n := by
    rw [← d.covers]
    exact subset_iUnion (fun j => (d.pieces j).region) i
  have h := edge_mem_vertices S.corners
  exact ⟨⟨sub (h _ (by simp)),S.a,S.ha,sub (h _ (by simp))⟩,
    ⟨sub (h _ (by simp)),S.b,S.hb,sub (h _ (by simp))⟩⟩

private theorem support_conflict {n} (d : RealDissection n) (hn : 3 ≤ n) (j : Fin n)
    (sw : Bool) {i u : Fin d.count} (diff : i≠u) {x y : Point}
    (xside : x∈segment ℝ (vertex n j.val) (vertex n (j.val+1)))
    (yside : y∈segment ℝ (vertex n j.val) (vertex n (j.val+1)))
    (clean : ¬SharedMismatch d sw x) (q e : Label) (bq : B≠q) (ae : A≠e)
    (xt : labelPoint (d.pieces i) sw B=x) (xu : labelPoint (d.pieces u) sw A=x)
    (yt : labelPoint (d.pieces i) sw A=y) {θ l h : ℝ} (lp : 0 < l) (hp : 0 < h)
    (ql : labelPoint (d.pieces i) sw q=x+l • ray θ)
    (el : labelPoint (d.pieces u) sw e=x+h • ray θ) : False := by
  have mt := matched d sw x clean i u B q A e bq ae xt xu θ l h lp hp ql el
  have qa : q=A := by cases q <;> cases e <;> simp_all [marked]
  rw [qa,yt] at ql
  obtain ⟨nf,sup,face⟩ := polygonSide_exposed n hn j
  rw [← face] at xside yside
  let f := dot (normal n j.val)
  let c := Real.cos (halfStep n)
  have fx : f x=c := xside.2
  have fy : f y=c := yside.2
  have fr : f (ray θ)=0 := by
    rw [ql,map_add,map_smul,smul_eq_mul,fx] at fy
    exact (mul_eq_zero.mp (show l*f (ray θ)=0 by linarith)).resolve_left lp.ne'
  have sub (k : Fin d.count) : (d.pieces k).region⊆polygon n := by
    rw [← d.covers]
    exact subset_iUnion (fun j => (d.pieces j).region) k
  have mem (k : Fin d.count) (v : Label) : labelPoint (d.pieces k) sw v∈(d.pieces k).region :=
    subset_convexHull ℝ _ (labelPoint_mem _ _ _)
  have xi := xt ▸ mem i B
  have xj := xu ▸ mem u A
  have yi := yt ▸ mem i A
  have zj := el ▸ mem u e
  rw [ql] at yi
  let δ := min l h
  have pos : 0 < δ := lt_min lp hp
  have pi := shrink _ (convex_convexHull _ _) x (ray θ) xi lp pos.le (min_le_left l h) yi
  have pj := shrink _ (convex_convexHull _ _) x (ray θ) xj hp pos.le (min_le_right l h) zj
  have eq := shared_face_subsingleton _ _ (EdgeIndex.nd d i) (EdgeIndex.nd d u) (d.disjoint i u diff) f nf c
    (fun w hw => sup w (sub i hw)) (fun w hw => sup w (sub u hw))
    (show x∈_ from ⟨⟨xi,xj⟩,fx⟩) (show x+δ • ray θ∈_ from ⟨⟨pi,pj⟩,by simp [map_add,map_smul,fr,fx]⟩)
  have zero : δ • ray θ=0 := by simpa using (congrArg (fun w : Point => w-x) eq.symm)
  have no := (smul_eq_zero.mp zero).resolve_left pos.ne'
  have h1 := congrArg Prod.fst no
  have h2 := congrArg Prod.snd no
  change Real.cos θ=0 at h1
  change Real.sin θ=0 at h2
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem corner_endpoint {n} (d : RealDissection n) (hn : AllowedOrder n) (sw : Bool)
    (j : Fin n) (i : Fin d.count) (l e : Label) (ne : l≠e) (x y : Point)
    (hx : x∈segment ℝ (vertex n j.val) (vertex n (j.val+1)))
    (hy : y∈segment ℝ (vertex n j.val) (vertex n (j.val+1)))
    (corner : ∃ k : Fin n,x=vertex n k.val)
    (atX : labelPoint (d.pieces i) sw l=x) (atY : labelPoint (d.pieces i) sw e=y)
    (clean : ¬SharedMismatch d sw x) (paired : (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).q)
    (norm : (d.prototype.C=2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).r=0) ∨
      (d.prototype.C=1-2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=0 ∧ (vertexCounts d.pieces x).r=1)) :
    if d.prototype.C=2/(n:ℝ) then l=A ∨ (l=B ∧ e=C) else l=C := by
  classical
  have present : 0 < (atLabel d.pieces sw x l).card := Finset.card_pos.mpr ⟨i,by simpa [atLabel] using atX⟩
  rcases norm with ⟨angle,p,r⟩|⟨angle,p,r⟩
  · rw [if_pos angle]
    have nl : l≠C := by rintro rfl; cases sw <;> change 0 < (vertexCounts d.pieces x).r at present <;> omega
    by_cases la : l=A
    · exact Or.inl la
    have lb : l=B := by cases l <;> tauto
    right
    refine ⟨lb,?_⟩
    subst l
    by_contra ec
    have ea : e=A := by cases e <;> tauto
    subst e
    have num : (atLabel d.pieces sw x A).card=1 := by cases sw <;> first | exact p | exact paired.symm.trans p
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (atLabel d.pieces sw x A).card by omega)
    have ux : labelPoint (d.pieces u) sw A=x := by simpa [atLabel] using hu
    have iu : i≠u := by
      rintro rfl
      exact (by decide : B≠A) (labelPoint_injective _ (EdgeIndex.nd d i) sw (atX.trans ux.symm))
    obtain ⟨a,b,alo,ab,bhi,bw,⟨S⟩⟩ := on_polygon_side d hn.1 j x hx i (atX ▸ labelPoint_mem _ _ _)
    obtain ⟨c,h,clo,ch,hhi,hw,⟨T⟩⟩ := on_polygon_side d hn.1 j x hx u (ux ▸ labelPoint_mem _ _ _)
    have width {k : Fin d.count} {v : Label} {m z : ℝ} (s : SectorAt (d.pieces k) x m z)
        (mz : m < z) (zw : z-m < Real.pi) (vx : labelPoint (d.pieces k) sw v=x) :
        z-m=Real.pi*labelAngle d.prototype sw v := by
      have ang := point_angle _ _ (d.congruent k) sw v s.corners vx (EdgeIndex.nd d k)
      rw [angle_of_rays x m z s.a s.b s.ha s.hb ⟨by linarith,zw.le⟩] at ang
      exact ((div_eq_iff Real.pi_ne_zero).mp ang).trans (mul_comm _ _)
    have wB := width S ab bw atX
    have wA := width T ch hw ux
    have sum := label_sum d.prototype d.nd sw A B C (by decide) (by decide) (by decide)
    have ca : labelAngle d.prototype sw C=d.prototype.C := by cases sw <;> rfl
    rw [ca,angle] at sum
    obtain ⟨k,kx⟩ := corner
    have mass := polygon_corner n hn.1 k
    rw [← kx] at mass
    have total : (b-a)+(h-c)=Real.pi*(1-2/(n:ℝ)) := by rw [wB,wA]; linear_combination Real.pi*sum
    rw [← total] at mass
    obtain ⟨pa,pb⟩ := sector_ends d S
    obtain ⟨pc,ph⟩ := sector_ends d T
    have cv : Convex ℝ (polygon n) := convex_convexHull _ _
    have sep := sector_order (EdgeIndex.nd d i) (EdgeIndex.nd d u) (d.disjoint i u iu) S T ab ch bw hw
    obtain ⟨s,rs⟩ := read_exists _ sw S.corners
    obtain ⟨t,rt⟩ := read_exists _ sw T.corners
    have sl := labelPoint_injective _ (EdgeIndex.nd d i) sw (rs.left.trans atX.symm)
    have tl := labelPoint_injective _ (EdgeIndex.nd d u) sw (rt.left.trans ux.symm)
    have lr (v : Supported) : v.left≠v.right := by cases v <;> decide
    have lm (v : Supported) : v.left≠v.apex := by cases v <;> decide
    rcases sep with bc|ha
    · have touch := no_gap cv ab ch (by linarith) bc mass pa pb pc ph
      subst c
      exact support_conflict d hn.1 j sw iu hx hy clean s.apex t.right (sl ▸ lm s) (tl ▸ lr t)
        atX ux atY S.hb T.ha rs.apex rt.right
    · have other : angularMeasure (polygon n) x=ENNReal.ofReal ((h-c)+(b-a)) := by rw [add_comm (h-c)]; exact mass
      have touch := no_gap cv ch ab (by linarith) ha other pc ph pa pb
      subst a
      exact support_conflict d hn.1 j sw iu hx hy clean s.right t.apex (sl ▸ lr s) (tl ▸ lm t)
        atX ux atY S.ha T.hb rs.right rt.apex
  · have diff : d.prototype.C≠2/(n:ℝ) := by
      intro e
      have z := angle.symm.trans e
      have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by have := hn.1; omega)
      field_simp [nz] at z
      have four : n=4 := by exact_mod_cast (show (n:ℝ)=4 by linarith)
      exact hn.2.2.1 four
    rw [if_neg diff]
    have pq := paired.symm.trans p
    cases l <;> cases sw <;> first | rfl |
      change 0 < (vertexCounts d.pieces x).p at present; omega |
      change 0 < (vertexCounts d.pieces x).q at present; omega

theorem clean_corner_start {n} (d : RealDissection n) (hn : AllowedOrder n) (sw : Bool)
    (j : Fin n) (i : Fin d.count) (s : Supported) (z : Point) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (read : Reads (d.pieces i) sw s (vertex n j.val) (AffineMap.lineMap (vertex n j.val) (vertex n (j.val+1)) r) z)
    (clean : ¬SharedMismatch d sw (vertex n j.val))
    (paired : (vertexCounts d.pieces (vertex n j.val)).p=(vertexCounts d.pieces (vertex n j.val)).q)
    (norm : (d.prototype.C=2/(n:ℝ) ∧ (vertexCounts d.pieces (vertex n j.val)).p=1 ∧ (vertexCounts d.pieces (vertex n j.val)).r=0) ∨
      (d.prototype.C=1-2/(n:ℝ) ∧ (vertexCounts d.pieces (vertex n j.val)).p=0 ∧ (vertexCounts d.pieces (vertex n j.val)).r=1)) :
    Start (decide (d.prototype.C=2/(n:ℝ))) s := by
  simpa [Start] using corner_endpoint d hn sw j i s.left s.right (by cases s <;> decide) _ _
    (left_mem_segment ℝ _ _) (lineMap_mem_segment ℝ _ _ ⟨hr.le,hr'⟩) ⟨j,rfl⟩ read.left read.right clean paired norm

theorem clean_corner_finish {n} (d : RealDissection n) (hn : AllowedOrder n) (sw : Bool)
    (j : Fin n) (i : Fin d.count) (s : Supported) (z : Point) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (read : Reads (d.pieces i) sw s (AffineMap.lineMap (vertex n j.val) (vertex n (j.val+1)) r) (vertex n (j.val+1)) z)
    (clean : ¬SharedMismatch d sw (vertex n (j.val+1)))
    (paired : (vertexCounts d.pieces (vertex n (j.val+1))).p=(vertexCounts d.pieces (vertex n (j.val+1))).q)
    (norm : (d.prototype.C=2/(n:ℝ) ∧ (vertexCounts d.pieces (vertex n (j.val+1))).p=1 ∧ (vertexCounts d.pieces (vertex n (j.val+1))).r=0) ∨
      (d.prototype.C=1-2/(n:ℝ) ∧ (vertexCounts d.pieces (vertex n (j.val+1))).p=0 ∧ (vertexCounts d.pieces (vertex n (j.val+1))).r=1)) :
    Finish (decide (d.prototype.C=2/(n:ℝ))) s := by
  have wrap : ∃ k : Fin n,vertex n (j.val+1)=vertex n k.val := by
    by_cases lt : j.val+1 < n
    · exact ⟨⟨_,lt⟩,rfl⟩
    · rw [show j.val+1=n by have := j.isLt; omega,vertex_wrap hn.1]
      exact ⟨⟨0,by have := hn.1; omega⟩,rfl⟩
  simpa [Finish] using corner_endpoint d hn sw j i s.right s.left (by cases s <;> decide) _ _
    (right_mem_segment ℝ _ _) (lineMap_mem_segment ℝ _ _ ⟨hr,hr'.le⟩) wrap read.right read.left clean paired norm

end RegularPolygonTiling.MismatchRouting
