module

public import RegularPolygonTiling.BoundaryIntervals

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open Set Fan

private theorem permPair {α : Type*} {x y a b : α} (h : [x,y].Perm [a,b]) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have hm := h.mem_iff.mp (show x ∈ [x,y] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with hx|hx <;> subst x
  · left; exact ⟨rfl,by simpa using ((List.perm_cons _).mp h)⟩
  · right
    have eq := (List.perm_cons _).mp (h.trans (List.Perm.swap _ _ _))
    exact ⟨rfl,by simpa using eq⟩

theorem perm3 {α : Type*} {x y z a b c : α} (h : [x,y,z].Perm [a,b,c]) :
    (x=a ∧ y=b ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
    (x=b ∧ y=a ∧ z=c) ∨ (x=b ∧ y=c ∧ z=a) ∨
    (x=c ∧ y=a ∧ z=b) ∨ (x=c ∧ y=b ∧ z=a) := by
  have hm := h.mem_iff.mp (show x ∈ [x,y,z] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with hx|hx|hx <;> subst x
  · have := permPair ((List.perm_cons _).mp h); tauto
  · have h' : [_,_,_].Perm [b,a,c] := h.trans (List.Perm.swap _ _ _)
    have := permPair ((List.perm_cons _).mp h'); tauto
  · have hc : [c,a,b].Perm [a,b,c] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    have rest : [y,z].Perm [a,b] := (List.perm_cons c).mp (h.trans hc.symm)
    rcases permPair rest with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hy,hz⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hy,hz⟩))))

theorem edge_mem_vertices {t : Triangle} {x y z : Point} (e : IsTileEdge t x y z) :
    ∀ u ∈ ({x,y,z} : Set Point), u ∈ t.region := by
  intro u hu
  have h : u ∈ [x,y,z] := by simpa using hu
  have h' := (List.Perm.mem_iff e).mp h
  apply subset_convexHull ℝ {t.p,t.q,t.r}
  simpa using h'

theorem angle_reverse (x y z : Point) : angleAt x z y = angleAt x y z := by
  unfold angleAt
  apply congrArg (fun v : ℝ => Real.arccos v / Real.pi)
  rw [mul_comm (Real.sqrt _) (Real.sqrt _)]
  congr 1 <;> ring

private theorem dist_reverse (x y : Point) : squaredDistance x y = squaredDistance y x := by
  unfold squaredDistance; ring

private theorem cosine_form (x y z : Point) : angleAt x y z =
    Real.arccos ((squaredDistance x y + squaredDistance x z - squaredDistance y z) /
      (2*(Real.sqrt (squaredDistance x y)*Real.sqrt (squaredDistance x z))))/Real.pi := by
  unfold angleAt
  apply congrArg (fun v : ℝ => Real.arccos v / Real.pi)
  have e : squaredDistance x y + squaredDistance x z - squaredDistance y z =
      2*((y.1-x.1)*(z.1-x.1)+(y.2-x.2)*(z.2-x.2)) := by unfold squaredDistance; ring
  rw [e,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem angles_sss {s t : Triangle} (h : s.congruent t) : s.angles = t.angles := by
  obtain ⟨e,f,g⟩ := h
  have e' : squaredDistance s.r s.q = squaredDistance t.r t.q := by simpa only [dist_reverse s.r s.q,dist_reverse t.r t.q] using e
  have f' : squaredDistance s.p s.r = squaredDistance t.p t.r := by simpa only [dist_reverse s.p s.r,dist_reverse t.p t.r] using f
  have g' : squaredDistance s.q s.p = squaredDistance t.q t.p := by simpa only [dist_reverse s.q s.p,dist_reverse t.q t.p] using g
  simp only [Triangle.angles,cosine_form,e,f,g,e',f',g']

theorem ordered_angles {t : Triangle} {x y z : Point} (e : IsTileEdge t x y z) :
    [angleAt x y z,angleAt y z x,angleAt z x y].Perm t.angles := by
  rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    unfold Triangle.angles
    first
    | exact List.Perm.refl _
    | try simp only [angle_reverse t.p t.q t.r,angle_reverse t.q t.r t.p,
        angle_reverse t.r t.p t.q]
      first
      | exact List.Perm.cons _ (List.Perm.swap _ _ _)
      | exact List.Perm.swap _ _ _
      | exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      | exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      | exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
          (List.Perm.swap _ _ _))

/-- On an exposed shortest side of an actual congruent tile in the decagon
case the two endpoint angles, in either order, are 36 and 126 degrees. -/
theorem decagon_short_angles {s t : Triangle} (ht : t.nondegenerate) (con : s.congruent t)
    (perm : t.angles.Perm decagonKey.angles) {x y z : Point} (e : IsTileEdge s x y z)
    (short : sideLength x y ≤ t.sineScale * Real.sin (Real.pi/10)) :
    (angleAt x y z = 2/10 ∧ angleAt y x z = 7/10) ∨
    (angleAt x y z = 7/10 ∧ angleAt y x z = 2/10) := by
  let T : Triangle := ⟨x,y,z⟩
  have hs : s.cross ≠ 0 := by
    intro ez
    have H := abs_cross_of_congruent con
    rw [ez,abs_zero] at H
    exact (sub_ne_zero.mpr ht) (abs_eq_zero.mp H.symm)
  have hscale : s.sineScale = t.sineScale := by
    rcases con with ⟨a,b,c⟩
    simp only [Triangle.sineScale,sideLength,a,b,c,abs_cross_of_congruent (show s.congruent t from ⟨a,b,c⟩)]
  have scale : T.sineScale = s.sineScale ∧ T.nondegenerate := by
    rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    all_goals
      have hc : T.cross = s.cross ∨ T.cross = -s.cross := by
        dsimp [T,Triangle.cross]; first | left; ring_nf; done | right; ring
      have ca : |T.cross| = |s.cross| := hc.elim (fun e => by rw [e])
        (fun e => by rw [e,abs_neg])
      have nz : T.cross ≠ 0 := fun e => hs (abs_eq_zero.mp (by simpa only [e,abs_zero] using ca.symm))
      refine ⟨?_,sub_ne_zero.mp nz⟩
      all_goals
        unfold Triangle.sineScale
        rw [ca] <;> congr 1 <;> dsimp only [T,sideLength] <;>
          (try simp only [dist_reverse s.p s.r,dist_reverse s.q s.p,dist_reverse s.r s.q]) <;> ring
  have side := (T.sineScale_spec scale.2).2.2.2.1
  change T.sineScale * Real.sin (Real.pi * angleAt z x y) = sideLength x y at side
  rw [scale.1,hscale] at side
  have small := (mul_le_mul_iff_right₀ (t.sineScale_spec ht).1).mp (side.trans_le short)
  have sp : s.angles.Perm decagonKey.angles := by rw [angles_sss con]; exact perm
  have angles := (ordered_angles e).trans sp
  have key : decagonKey.angles = ([1/10,2/10,7/10] : List ℝ) := by norm_num [Key.angles,Key.rationals,decagonKey]
  rw [key] at angles
  have inc (a b : ℝ) (h₀ : -(Real.pi/2) ≤ a) (hπ : b ≤ Real.pi/2) (hlt : a < b) :
      Real.sin a < Real.sin b := Real.sin_lt_sin_of_lt_of_le_pi_div_two h₀ hπ hlt
  have h2 : Real.sin (Real.pi/10) < Real.sin (Real.pi*(2/10)) :=
    inc _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h7 : Real.sin (Real.pi/10) < Real.sin (Real.pi*(7/10)) := by
    rw [← Real.sin_pi_sub (Real.pi*(7/10))]
    apply inc <;> linarith [Real.pi_pos]
  rw [angle_reverse y z x]
  rcases perm3 angles with h|h|h|h|h|h <;> obtain ⟨a,b,c⟩ := h <;> rw [c] at small <;> first | exact (not_lt_of_ge small h2).elim | exact (not_lt_of_ge small h7).elim | tauto

private theorem ray_norm (α : ℝ) : (ray α).1^2 + (ray α).2^2 = 1 := by
  dsimp [ray]; linarith only [Real.sin_sq_add_cos_sq α]

/-- Resolve the apex direction relative to the directed base, choosing the
side of the base by the sign of the determinant. -/
theorem apex_direction (o x z : Point) (α l s : ℝ) (hl : 0 < l) (hs : s=1 ∨ s = -1)
    (e : x-o = l • ray α) (hside : 0 ≤ s * det (ray α) (z-o))
    (θ : ℝ) (hθ : angleAt o x z = θ) (h₀ : 0 < θ) (h₁ : θ < 1) (hproper : 0 < sideLength o z ∨ θ ≠ 1/2) :
    ∃ k : ℝ, 0 < k ∧ z-o = k • ray (α + s*(Real.pi*θ)) := by
  let W := z-o
  let X := dot (ray α) W
  let Y := det (ray α) W
  let k := sideLength o z
  have basis := ray_norm α
  have gram : X^2 + Y^2 = k^2 := by
    dsimp [X,Y,W,k,sideLength,dot,det]
    rw [Real.sq_sqrt (by unfold squaredDistance; positivity)]
    unfold squaredDistance
    change ((ray α).1*(z.1-o.1)+(ray α).2*(z.2-o.2))^2 +
      ((ray α).1*(z.2-o.2)-(ray α).2*(z.1-o.1))^2 = _
    linear_combination ((z.1-o.1)^2+(z.2-o.2)^2)*basis
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  change x.1-o.1 = l*(ray α).1 at ex
  change x.2-o.2 = l*(ray α).2 at ey
  have lx : sideLength o x = l := by
    have sq : squaredDistance o x = l^2 := by
      unfold squaredDistance
      rw [show o.1-x.1 = -(x.1-o.1) by ring,show o.2-x.2 = -(x.2-o.2) by ring,ex,ey]
      linear_combination l^2*basis
    rw [sideLength,sq,Real.sqrt_sq hl.le]
  have eq : Real.arccos (X/k) = Real.pi*θ := by
    unfold angleAt at hθ
    change Real.arccos (_ /(sideLength o x * k))/Real.pi = θ at hθ
    have numerator : (x.1-o.1)*(z.1-o.1)+(x.2-o.2)*(z.2-o.2) = l*X := by
      rw [ex,ey]; dsimp [X,W,dot]; ring
    rw [numerator,lx,mul_div_mul_left _ _ hl.ne'] at hθ
    linarith [(div_eq_iff Real.pi_ne_zero).mp hθ]
  have kp : 0 < k := by
    have kn : 0 ≤ k := Real.sqrt_nonneg _
    by_contra! h
    have hz : k=0 := le_antisymm h kn
    rcases hproper with pos|hhalf
    · exact h.not_gt pos
    apply hhalf
    rw [hz,div_zero,Real.arccos_zero] at eq
    apply (mul_left_cancel₀ Real.pi_ne_zero)
    linarith only [eq]
  have bounds : -1 ≤ X/k ∧ X/k ≤ 1 := by
    have hk : |X| ≤ k := (sq_le_sq₀ (abs_nonneg _) kp.le).mp
      (by rw [sq_abs]; nlinarith [sq_nonneg Y])
    have hh := abs_le.mp hk
    exact ⟨(le_div_iff₀ kp).2 (by linarith [hh.1]),(div_le_iff₀ kp).2 (by linarith [hh.2])⟩
  have co := Real.cos_arccos bounds.1 bounds.2
  rw [eq] at co
  have xc : X = k*Real.cos (Real.pi*θ) := by
    have h := (div_eq_iff kp.ne').mp co.symm
    linarith only [h,mul_comm k (Real.cos (Real.pi*θ))]
  have si : 0 ≤ Real.sin (Real.pi*θ) := (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h₀)
    (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h₁)])).le
  have yc : s*Y = k*Real.sin (Real.pi*θ) := by
    have sq : (s*Y)^2 = (k*Real.sin (Real.pi*θ))^2 := by
      rw [xc] at gram
      rcases hs with rfl|rfl <;>
        nlinarith only [gram,congrArg (k^2 * ·) (Real.sin_sq_add_cos_sq (Real.pi*θ))]
    have nonneg : 0 ≤ s * Y := hside
    simpa only [abs_of_nonneg nonneg,abs_of_nonneg (mul_nonneg kp.le si)] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp sq
  refine ⟨k,kp,?_⟩
  have rx : W.1 = (ray α).1*X-(ray α).2*Y := by
    dsimp [X,Y,dot,det]; linear_combination -W.1*basis
  have ry : W.2 = (ray α).2*X+(ray α).1*Y := by
    dsimp [X,Y,dot,det]; linear_combination -W.2*basis
  rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul] at yc ⊢
  all_goals
    apply Prod.ext
    · change W.1 = _
      rw [rx,xc]
      dsimp [ray]
      rw [Real.cos_add]
      try simp only [Real.cos_neg,Real.sin_neg]
      dsimp [Y,det,ray] at yc ⊢
      first | linear_combination -Real.sin α * yc | linear_combination Real.sin α * yc
    · change W.2 = _
      rw [ry,xc]
      dsimp [ray]
      rw [Real.sin_add]
      try simp only [Real.cos_neg,Real.sin_neg]
      dsimp [Y,det,ray] at yc ⊢
      first | linear_combination Real.cos α * yc | linear_combination -Real.cos α * yc


private theorem linear_strict_between (g : Point →ₗ[ℝ] ℝ) (hg : g ≠ 0)
    (l u v : ℝ) (hlu : l < u) (huv : u < v) (hp : v-l < Real.pi)
    (gl : g (ray l) ≤ 0) (gv : g (ray v) ≤ 0) : g (ray u) < 0 := by
  have sh : 0 < Real.sin (v-l) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hp
  have sl : 0 < Real.sin (v-u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sv : 0 < Real.sin (u-l) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have split : Real.sin (v-l) • ray u =
      Real.sin (v-u) • ray l + Real.sin (u-l) • ray v := by
    apply Prod.ext <;> dsimp [ray] <;> rw [Real.sin_sub,Real.sin_sub,Real.sin_sub] <;> ring
  have rel := congrArg g split
  simp only [map_smul,map_add,smul_eq_mul] at rel
  have one : g (ray l) < 0 ∨ g (ray v) < 0 := by
    by_contra! both
    obtain ⟨hl,hv⟩ := both
    have el := le_antisymm gl hl
    have ev := le_antisymm gv hv
    rw [lin_expand g] at el ev
    have hd := det_ray l v
    unfold det at hd
    have nonz : (ray l).1*(ray v).2 - (ray l).2*(ray v).1 ≠ 0 := by rw [hd]; exact sh.ne'
    apply hg
    apply lin_zero
    · apply (mul_eq_zero.mp (show ((ray l).1*(ray v).2 - (ray l).2*(ray v).1)*g (1,0)=0 by
        linear_combination (ray v).2*el - (ray l).2*ev)).resolve_left nonz
    · apply (mul_eq_zero.mp (show ((ray l).1*(ray v).2 - (ray l).2*(ray v).1)*g (0,1)=0 by
        linear_combination (ray l).1*ev - (ray v).1*el)).resolve_left nonz
  apply (mul_lt_mul_iff_right₀ sh).mp
  rw [mul_zero,rel]
  rcases one with h|h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg sl h) (mul_nonpos_of_nonneg_of_nonpos sv.le gv)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos sl.le gl) (mul_neg_of_pos_of_neg sv h)

/-- At a common point of two packed triangles, the interiors of their
incident angular sectors cannot share a direction. Angles are unwrapped
in radians, so the test works across the 2π branch cut. -/
theorem boundary_sectors_disjoint (s t : Triangle) (hs : s.nondegenerate) (ht : t.nondegenerate)
    (pack : Disjoint (interior s.region) (interior t.region)) (o : Point)
    (os : o ∈ s.region) (ot : o ∈ t.region) (l₁ h₁ l₂ h₂ : ℝ)
    (slo : ∃ a : ℝ, 0 < a ∧ o+a • ray l₁ ∈ s.region)
    (shi : ∃ b : ℝ, 0 < b ∧ o+b • ray h₁ ∈ s.region)
    (tlo : ∃ a : ℝ, 0 < a ∧ o+a • ray l₂ ∈ t.region)
    (thi : ∃ b : ℝ, 0 < b ∧ o+b • ray h₂ ∈ t.region)
    (sπ : h₁-l₁ < Real.pi) (tπ : h₂-l₂ < Real.pi) (u : ℝ)
    (us : l₁ < u ∧ u < h₁) (ut : l₂ < u ∧ u < h₂) : False := by
  have cv₁ : Convex ℝ s.region := convex_convexHull _ _
  have cv₂ : Convex ℝ t.region := convex_convexHull _ _
  obtain ⟨f,b,fs,ft⟩ := geometric_hahn_banach_open_open cv₁.interior isOpen_interior
    cv₂.interior isOpen_interior pack
  have ssub : s.region ⊆ {x | f x ≤ b} := by
    intro x hx
    apply closure_minimal (fun x (h : x ∈ interior s.region) => (fs x h).le) (isClosed_Iic.preimage f.continuous)
    simpa [cv₁.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside s hs)] using subset_closure hx
  have tsub : t.region ⊆ {x | b ≤ f x} := by
    intro x hx
    apply closure_minimal (fun x (h : x ∈ interior t.region) => (ft x h).le) (isClosed_Ici.preimage f.continuous)
    simpa [cv₂.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside t ht)] using subset_closure hx
  have fo : f o = b := le_antisymm (ssub os) (tsub ot)
  have ne : f.toLinearMap ≠ 0 := by
    intro ef
    obtain ⟨x,hx⟩ := nonempty_inside s hs
    have e (y : Point) : f y = 0 := congrArg (fun g : Point →ₗ[ℝ] ℝ => g y) ef
    have h := fs x hx
    rw [e x,← fo,e o] at h
    exact lt_irrefl _ h
  have neg (v : ℝ) (h : ∃ a : ℝ, 0 < a ∧ o+a • ray v ∈ s.region) : f (ray v) ≤ 0 := by
    obtain ⟨a,ap,aa⟩ := h
    have le : f (o+a • ray v) ≤ b := ssub aa
    rw [map_add,map_smul,smul_eq_mul,fo] at le
    exact nonpos_of_mul_nonpos_right (by linarith : a * f (ray v) ≤ 0) ap
  have pos (v : ℝ) (h : ∃ a : ℝ, 0 < a ∧ o+a • ray v ∈ t.region) : (-f.toLinearMap) (ray v) ≤ 0 := by
    obtain ⟨a,ap,aa⟩ := h
    have le : b ≤ f (o+a • ray v) := tsub aa
    rw [map_add,map_smul,smul_eq_mul,fo] at le
    change -f (ray v) ≤ 0
    exact neg_nonpos.mpr (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a * f (ray v)) ap)
  have x := linear_strict_between f.toLinearMap ne _ _ _ us.1 us.2 sπ (neg _ slo) (neg _ shi)
  have y := linear_strict_between (-f.toLinearMap) (neg_ne_zero.mpr ne) _ _ _ ut.1 ut.2 tπ (pos _ tlo) (pos _ thi)
  change f (ray u) < 0 at x
  change -f (ray u) < 0 at y
  linarith


/-- Two rays at a triangle vertex, in increasing angular order. -/
structure SectorAt (t : Triangle) (o : Point) (l h : ℝ) where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  corners : IsTileEdge t o (o+a • ray l) (o+b • ray h)

private theorem det_add_scale (o x : Point) (r : ℝ) (w : Point) :
    det w ((o+r • x)-o) = r*det w x := by dsimp [det]; ring

/-- Two successive boundary pieces occupy at most the angular interval
from the outgoing tangent to the reverse incoming tangent. This includes
joins at a polygon vertex and joins in the middle of a side. -/
theorem joint_angle_bound {m : ℕ} (p : Fin m → Triangle)
    (nd : ∀ i, (p i).nondegenerate)
    (pack : ∀ i j, i≠j → Disjoint (interior (p i).region) (interior (p j).region))
    (i j : Fin m) (o : Point) (base turn α β : ℝ)
    (left : SectorAt (p i) o (base+Real.pi-Real.pi*α) (base+Real.pi))
    (right : SectorAt (p j) o (base+turn) (base+turn+Real.pi*β))
    (ha : 0 < α ∧ α < 1) (hb : 0 < β ∧ β < 1)
    (ht : 0 ≤ turn) (hroom : turn+Real.pi*max α β < Real.pi) :
    turn + Real.pi*α + Real.pi*β ≤ Real.pi := by
  obtain ⟨aa,bb,pa,pb,lc⟩ := left
  obtain ⟨cc,dd,pc,pd,rc⟩ := right
  let h₁ := base+Real.pi
  let l₁ := h₁-Real.pi*α
  let l₂ := base+turn
  let h₂ := l₂+Real.pi*β
  have rmβ : turn+Real.pi*β < Real.pi := by
    have := mul_le_mul_of_nonneg_left (le_max_right α β) Real.pi_pos.le; linarith
  have hpos : 0 < Real.sin (h₁-h₂) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [h₁,h₂,l₂] <;> nlinarith [mul_pos Real.pi_pos hb.1]
  have hneg : Real.sin (l₂-h₂) ≤ 0 := by
    rw [← neg_sub h₂ l₂,Real.sin_neg,neg_nonpos]
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).le <;> dsimp [h₂] <;>
      nlinarith [mul_pos Real.pi_pos hb.1,mul_pos Real.pi_pos (sub_pos.mpr hb.2)]
  have diff : i≠j := by
    rintro rfl
    have H : o+bb • ray h₁ ∈ [o,o+cc • ray l₂,o+dd • ray h₂] :=
      (List.Perm.mem_iff rc).mpr ((List.Perm.mem_iff lc).mp (by simp [h₁]))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    have strict : 0 < det (ray h₂) ((o+bb • ray h₁)-o) := by
      rw [det_add_scale,det_ray]; exact mul_pos pb hpos
    rcases H with e|e|e <;> rw [e] at strict
    · simpa [det] using strict
    · rw [det_add_scale,det_ray] at strict
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos pc.le hneg)) strict
    · rw [det_add_scale,det_ray,sub_self,Real.sin_zero,mul_zero] at strict
      exact (lt_irrefl _ strict).elim
  have sm := edge_mem_vertices lc
  have tm := edge_mem_vertices rc
  by_contra! crossed
  let u := (max l₁ l₂ + min h₁ h₂)/2
  have pA := mul_pos Real.pi_pos ha.1
  have pB := mul_pos Real.pi_pos hb.1
  have sep : max l₁ l₂ < min h₁ h₂ := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    dsimp [l₁,l₂,h₁,h₂]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have us : l₁ < u ∧ u < h₁ := by
    dsimp only [u]; constructor <;> linarith [le_max_left l₁ l₂, min_le_left h₁ h₂]
  have ut : l₂ < u ∧ u < h₂ := by
    dsimp only [u]; constructor <;> linarith [le_max_right l₁ l₂, min_le_right h₁ h₂]
  exact boundary_sectors_disjoint _ _ (nd i) (nd j) (pack i j diff) o
    (sm _ (by simp)) (tm _ (by simp)) _ _ _ _
    ⟨aa,pa,sm _ (by simp [l₁,h₁])⟩ ⟨bb,pb,sm _ (by simp [h₁])⟩
    ⟨cc,pc,tm _ (by simp [l₂])⟩ ⟨dd,pd,tm _ (by simp [h₂,l₂])⟩
    (by dsimp [l₁,h₁]; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr ha.2)])
    (by dsimp [h₂,l₂]; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hb.2)]) u us ut

end RegularPolygonTiling
