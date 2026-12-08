module

public import RegularPolygonTiling.DecagonEdge
public import RegularPolygonTiling.AngularPacking

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Fan Set

private def tangent (j : ℕ) : ℝ := start 10 j + halfStep 10 + Real.pi/2

private theorem chord_vector (j : ℕ) :
    vertex 10 (j+1) - vertex 10 j = (2*Real.sin (halfStep 10)) • ray (tangent j) := by
  let h := halfStep 10
  let a := start 10 j + h
  have b : start 10 j = a-h := by dsimp [a]; ring
  have c : start 10 (j+1) = a+h := by rw [start_succ]; dsimp [a,h]; ring
  change ray (start 10 (j+1)) - ray (start 10 j) = (2*Real.sin h) • ray (a+Real.pi/2)
  rw [b,c]
  apply Prod.ext
  · dsimp [ray]
    rw [Real.cos_add_pi_div_two,Real.cos_add,Real.cos_sub]
    ring
  · dsimp [ray]
    rw [Real.sin_add_pi_div_two,Real.sin_add,Real.sin_sub]
    ring

private structure ShortEdge (t : Triangle) (x y : Point) (φ : ℝ) where
  α : ℝ
  β : ℝ
  labels : (α=2/10 ∧ β=7/10) ∨ (α=7/10 ∧ β=2/10)
  left : SectorAt t x φ (φ+Real.pi*α)
  right : SectorAt t y (φ+Real.pi-Real.pi*β) (φ+Real.pi)

private theorem short_edge_sectors {t s : Triangle} (ht : t.nondegenerate) (con : s.congruent t)
    (perm : t.angles.Perm decagonKey.angles) (j : Fin 10)
    (lo hi : ℝ) (hl : lo < hi) (z : Point)
    (members : s.region ⊆ polygon 10)
    (edge : IsTileEdge s (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) lo)
      (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) hi) z)
    (short : sideLength (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) lo)
      (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) hi) ≤
      t.sineScale * Real.sin (Real.pi/10)) :
    Nonempty (ShortEdge s (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) lo)
      (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) hi) (tangent j.val)) := by
  let a := vertex 10 j.val
  let b := vertex 10 (j.val+1)
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap a b
  let x := L lo
  let y := L hi
  let φ := tangent j.val
  let d := (hi-lo)*(2*Real.sin (halfStep 10))
  let α := angleAt x y z
  let β := angleAt y x z
  have labels : (α=2/10 ∧ β=7/10) ∨ (α=7/10 ∧ β=2/10) :=
    decagon_short_angles ht con perm edge short
  have valid : (0 < α ∧ α < 1 ∧ α≠1/2) ∧ (0 < β ∧ β < 1 ∧ β≠1/2) := by
    rcases labels with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> norm_num
  have dp : 0 < d := by
    apply mul_pos (sub_pos.mpr hl)
    apply mul_pos (by norm_num)
    apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [halfStep] <;> linarith [Real.pi_pos]
  have step : y-x = d • ray φ := by
    calc
      y-x = (hi-lo) • (b-a) := by
        dsimp [x,y,L]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        apply Prod.ext <;> dsimp <;> ring
      _ = d • ray φ := by rw [show b-a = _ from chord_vector j.val,smul_smul]
  have rev : ray (φ+Real.pi) = -ray φ := by
    apply Prod.ext <;> simp [ray,Real.cos_add_pi,Real.sin_add_pi]
  have back : x-y = d • ray (φ+Real.pi) := by
    rw [rev,smul_neg,← step,neg_sub]
  let f := dot (normal 10 j.val)
  obtain ⟨fa,fb⟩ := edge_projections 10 j.val
  have proj (r : ℝ) : f (L r) = Real.cos (halfStep 10) := by
    change dot (normal 10 j.val) (AffineMap.lineMap (vertex 10 j.val) (vertex 10 (j.val+1)) r)=_
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fa,fb]
    ring
  have zreg : z ∈ s.region := edge_mem_vertices edge _ (by simp)
  have zle : f z ≤ Real.cos (halfStep 10) := support_poly (by decide) j (members zreg)
  have sign (r : ℝ) : 0 ≤ det (ray φ) (z-L r) := by
    have he : det (ray φ) (z-L r) = -(f (z-L r)) := by
      dsimp only [f,φ,tangent,normal,det,ray,dot]
      rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [he,map_sub,proj]
    linarith
  obtain ⟨k,kp,kz⟩ := apex_direction x y z φ d 1 dp (Or.inl rfl) step
    (by simpa only [one_mul] using sign lo) α rfl valid.1.1 valid.1.2.1 (Or.inr valid.1.2.2)
  obtain ⟨m,mp,mz⟩ := apex_direction y x z (φ+Real.pi) d (-1) dp (Or.inr rfl) back
    (by rw [rev]; dsimp [det]; change 0 ≤ _; have := sign hi; dsimp [det] at this; linarith)
    β rfl valid.2.1 valid.2.2.1 (Or.inr valid.2.2.2)
  simp only [one_mul] at kz
  simp only [neg_one_mul,← sub_eq_add_neg] at mz
  have xy : x+d • ray φ = y := by rw [← step]; abel
  have xz : x+k • ray (φ+Real.pi*α) = z := by rw [← kz]; abel
  have yx : y+d • ray (φ+Real.pi) = x := by rw [← back]; abel
  have yz : y+m • ray (φ+Real.pi-Real.pi*β) = z := by rw [← mz]; abel
  refine ⟨⟨α,β,labels,⟨d,k,dp,kp,?_⟩,⟨m,d,mp,dp,?_⟩⟩⟩
  · rw [xy,xz]; exact edge
  · rw [yz,yx]
    have h : [y,z,x].Perm [x,y,z] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    exact h.trans edge

/-- The two angles at the ends of a shortest boundary edge are 36° and
126°. Mark the 126° end. Two marks cannot meet in the middle of a side.
At a decagon corner even one mark and one unmarked end exceed 144°. -/
theorem decagonMarkedSide : DecagonMarkedSide := by
  classical
  intro t ht perm m p con pack cover
  change ∃ (i : Fin 10) (j : Fin m) (x y : Point),
    (p j).region ∩ segment ℝ (vertex 10 i.val) (vertex 10 (i.val+1)) = segment ℝ x y ∧
    t.sineScale * Real.sin (Real.pi/10) < sideLength x y
  by_contra h
  have short (i : Fin 10) (j : Fin m) (x y : Point)
      (e : (p j).region ∩ segment ℝ (vertex 10 i.val) (vertex 10 (i.val+1)) = segment ℝ x y) :
      sideLength x y ≤ t.sineScale*Real.sin (Real.pi/10) :=
    le_of_not_gt (fun long => h ⟨i,j,x,y,e,long⟩)
  let L (i : Fin 10) : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap (vertex 10 i.val) (vertex 10 (i.val+1))
  have ins (j : Fin m) : (p j).region ⊆ polygon 10 := by
    rw [← cover]
    exact subset_iUnion (fun i => (p i).region) j
  have nd (j : Fin m) : (p j).nondegenerate := by
    apply sub_ne_zero.mp
    change (p j).cross ≠ 0
    intro e
    have h := abs_cross_of_congruent (con j)
    rw [e,abs_zero] at h
    exact (sub_ne_zero.mpr ht) (abs_eq_zero.mp h.symm)
  have P (i : Fin 10) : Nonempty (ChordPartition p (vertex 10 i.val) (vertex 10 (i.val+1))) := by
    obtain ⟨hf,sup,face⟩ := polygonSide_exposed 10 (by decide) i
    exact chordPartition_exists t ht p con pack cover _ _ (polygonSide_chord 10 (by decide) i).1
      _ hf _ sup face
  let D (i : Fin 10) := Classical.choice (P i)
  have E (i : Fin 10) (j : Fin m) (hj : (D i).lo j < (D i).hi j) :
      Nonempty (ShortEdge (p j) (L i ((D i).lo j)) (L i ((D i).hi j)) (tangent i.val)) := by
    obtain ⟨z,ed,face⟩ := (D i).tileEdge j hj
    exact short_edge_sectors ht (con j) perm i _ _ hj z (ins j) ed (short i j _ _ face)
  let edge (i : Fin 10) (j : Fin m) (hj : (D i).lo j < (D i).hi j) := Classical.choice (E i j hj)
  let marked (j : Fin m) := ∃ hj, (edge 1 j hj).β = 7/10
  have same (i j : Fin m) (hi : (D 1).lo i < (D 1).hi i) (hj : (D 1).lo j < (D 1).hi j)
      (meet : (D 1).hi i = (D 1).lo j) (ri : marked i) (lj : ¬ marked j) : False := by
    let a := edge 1 i hi
    let b := edge 1 j hj
    obtain ⟨_,ha⟩ := ri
    have hb : b.α=7/10 := by rcases b.labels with h|h; exact (lj ⟨hj,h.2⟩).elim; exact h.1
    have hl := a.right
    have hr := b.left
    rw [hb,← meet] at hr
    change a.β = 7/10 at ha
    have bound := joint_angle_bound p nd pack i j _ (tangent ((1 : Fin 10).val)) 0 a.β b.α hl
      (by simpa only [hb,add_zero] using hr) (by rw [ha]; norm_num) (by rw [hb]; norm_num)
      le_rfl (by rw [ha,hb,max_self,zero_add]; linarith [Real.pi_pos])
    rw [ha,hb] at bound
    linarith [Real.pi_pos]
  have corner (k : Fin 10) (l : Fin 10) (kl : l.val=k.val+1)
      (i j : Fin m) (hi : (D k).lo i < (D k).hi i) (hj : (D l).lo j < (D l).hi j)
      (ki : (D k).hi i=1) (lj : (D l).lo j=0)
      (mark : (edge k i hi).β=7/10 ∨ (edge l j hj).α=7/10) : False := by
    let a := edge k i hi
    let b := edge l j hj
    have tt : tangent l.val = tangent k.val+Real.pi/5 := by
      rw [kl]; unfold tangent; rw [start_succ]; unfold halfStep; norm_num; ring
    have hl := a.right
    have hr := b.left
    change SectorAt (p i) (L k ((D k).hi i)) _ _ at hl
    change SectorAt (p j) (L l ((D l).lo j)) _ _ at hr
    have mk : a.β=7/10 ∨ b.α=7/10 := mark
    rcases a.labels with ⟨_,h₁⟩|⟨_,h₁⟩ <;> rcases b.labels with ⟨h₂,_⟩|⟨h₂,_⟩
    all_goals
      rw [h₁,ki] at hl
      rw [h₂,lj] at hr
      simp only [L,AffineMap.lineMap_apply_module,sub_self,zero_smul,one_smul,zero_add,
        sub_zero,add_zero] at hl hr
      have samePoint := congrArg (vertex 10) kl.symm
      rw [samePoint] at hl
      rw [tt] at hr
      have ub := joint_angle_bound p nd pack i j (vertex 10 l.val) (tangent k.val) (Real.pi/5) a.β b.α
        (by simpa only [h₁] using hl) (by simpa only [h₂] using hr)
        (by rw [h₁]; norm_num) (by rw [h₂]; norm_num) (by positivity)
        (by rw [h₁,h₂]; norm_num <;> linarith [Real.pi_pos])
      rcases mk with mk|mk <;> rw [h₁,h₂] at ub <;> first | linarith [Real.pi_pos] | norm_num [h₁,h₂] at mk
  rcases (D 1).marked_endpoint marked with ⟨j,hj,j0,hm⟩|⟨i,hi,i1,hm⟩|⟨i,j,hi,hj,_,meet,hm,hn⟩
  · obtain ⟨i,i1,hi⟩ := (D 0).last
    apply corner 0 1 (by decide) i j hi hj i1 j0 (Or.inr ?_)
    rcases (edge 1 j hj).labels with h|h
    · exact (hm ⟨hj,h.2⟩).elim
    · exact h.1
  · obtain ⟨j,j0,hj⟩ := (D 2).first
    obtain ⟨_,ha⟩ := hm
    exact corner 1 2 (by decide) i j hi hj i1 j0 (Or.inl ha)
  · exact same i j hi hj meet hm hn

end RegularPolygonTiling
