module

public import RegularPolygonTiling.TilingArea

@[expose] public section

noncomputable section
namespace RegularPolygonTiling
open Set

/-- The three vertices of a triangle in the Cartesian model. -/
def Triangle.vertices (t : Triangle) : Set Point := {t.p,t.q,t.r}

/-- The part of a convex hull on a supporting line is exactly the hull of its
generating points lying on the line. A generator with positive weight must
attain the maximum of the linear functional. -/
theorem hull_support_line (s : Set Point) (f : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (hs : ∀ p ∈ s, f p ≤ c) :
    (convexHull ℝ s) ∩ {p | f p = c} = convexHull ℝ (s ∩ {p | f p = c}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hfx⟩
    obtain ⟨ι, inst, w, z, hw, hsum, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hx
    let : Fintype ι := inst
    have hfcomb : ∑ i, w i * f (z i) = f x := by
      rw [← hcomb, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hgap : ∑ i, w i * (c-f (z i)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hfcomb, hfx, sub_self]
    have hactive (i) (hi : w i ≠ 0) : f (z i) = c := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset ι)) => mul_nonneg (hw j) (sub_nonneg.mpr (hs _ (hz j))))).mp hgap
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left hi)).symm
    obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      simp [h] at hsum
    let p (i : ι) := if w i = 0 then z i₀ else z i
    refine mem_convexHull_of_exists_fintype w p hw hsum ?_ ?_
    · intro i
      by_cases hi : w i = 0
      · simpa only [p, ite_eq_left hi] using
          (show z i₀ ∈ s ∩ {u | f u = c} from ⟨hz i₀,hactive i₀ hi₀⟩)
      · simpa only [p, ite_eq_right hi] using
          (show z i ∈ s ∩ {u | f u = c} from ⟨hz i,hactive i hi⟩)
    · calc
        _ = ∑ i, w i • z i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases e : w i = 0 <;> simp [p,e]
        _ = x := hcomb
  · apply convexHull_min
    · rintro x ⟨hx,hfx⟩; exact ⟨subset_convexHull ℝ s hx,hfx⟩
    · apply (convex_convexHull ℝ s).inter
      intro x hx y hy a b _ _ hab
      change f (a • x + b • y) = c
      change f x = c at hx
      change f y = c at hy
      rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]

/-- On every supporting line, an actual tiling covers the polygon face by
the convex hulls of the on-line vertices of its individual tiles. -/
theorem tiles_supporting_face (n : ℕ) (t : Triangle) (h : Tiles n t)
    (f : Point →ₗ[ℝ] ℝ) (c : ℝ) (hs : ∀ x ∈ polygon n, f x ≤ c) :
    ∃ (m : ℕ) (pieces : Fin m → Triangle), 0 < m ∧
      (∀ i, (pieces i).congruent t) ∧
      (polygon n) ∩ {p | f p = c} =
        ⋃ i, convexHull ℝ ((pieces i).vertices ∩ {p | f p = c}) := by
  obtain ⟨m,hm,pieces,hcon,_,hu⟩ := h
  refine ⟨m,pieces,hm,hcon,?_⟩
  have face (i : Fin m) : (pieces i).region ∩ {p | f p = c} =
      convexHull ℝ ((pieces i).vertices ∩ {p | f p = c}) := by
    apply hull_support_line
    intro x hx
    apply hs
    rw [← hu]
    exact Set.mem_iUnion.mpr ⟨i,subset_convexHull ℝ (pieces i).vertices hx⟩
  rw [← hu]
  ext x
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [← face i]
    exact ⟨hi,he⟩
  · intro hmem
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hmem
    rw [← face i] at hi
    exact ⟨Set.mem_iUnion.mpr ⟨i,hi.1⟩,hi.2⟩


private theorem lin_expand (f : Point →ₗ[ℝ] ℝ) (x : Point) :
    f x = x.1 * f (1,0) + x.2 * f (0,1) := by
  have e : x = x.1 • (1,0) + x.2 • (0,1) := by ext <;> simp
  calc
    _ = f (x.1 • (1,0) + x.2 • (0,1)) := congrArg f e
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

private theorem lin_zero (f : Point →ₗ[ℝ] ℝ) (h : f (1,0) = 0) (k : f (0,1) = 0) : f = 0 := by
  apply LinearMap.ext
  intro x
  rw [lin_expand f x,h,k]
  simp

private theorem same_normal (f g : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) (v : Point) (hv : v ≠ 0)
    (hfv : f v = 0) (hgv : g v = 0) : ∃ r : ℝ, ∀ x, g x = r*f x := by
  rw [lin_expand f v] at hfv
  rw [lin_expand g v] at hgv
  have det : f (1,0)*g (0,1) - f (0,1)*g (1,0) = 0 := by
    by_cases h : v.1 = 0
    · have h₂ : v.2 ≠ 0 := fun h₂ => hv (Prod.ext h h₂)
      apply (mul_eq_zero.mp (show v.2*(f (1,0)*g (0,1) - f (0,1)*g (1,0)) = 0 by
        linear_combination (f (1,0))*hgv - (g (1,0))*hfv)).resolve_left h₂
    · exact (mul_eq_zero.mp (show v.1*(f (1,0)*g (0,1) - f (0,1)*g (1,0)) = 0 by
        linear_combination (g (0,1))*hfv - (f (0,1))*hgv)).resolve_left h
  by_cases h : f (1,0) = 0
  · have h₂ : f (0,1) ≠ 0 := fun e => hf (lin_zero _ h e)
    refine ⟨g (0,1)/f (0,1), fun x => ?_⟩
    rw [lin_expand f x,lin_expand g x]
    field_simp [h₂]
    linear_combination -x.1*det
  · refine ⟨g (1,0)/f (1,0), fun x => ?_⟩
    rw [lin_expand f x,lin_expand g x]
    field_simp [h]
    linear_combination x.2*det

private theorem line_not_all_vertices (t : Triangle) (ht : t.nondegenerate)
    (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    ¬ (f t.p = c ∧ f t.q = c ∧ f t.r = c) := by
  rintro ⟨hp,hq,hr⟩
  have ne : t.cross ≠ 0 := sub_ne_zero.mpr ht
  rw [lin_expand f t.p] at hp
  rw [lin_expand f t.q] at hq
  rw [lin_expand f t.r] at hr
  apply hf
  apply lin_zero
  · apply (mul_eq_zero.mp (show t.cross*f (1,0) = 0 by
      unfold Triangle.cross
      linear_combination (t.r.2-t.p.2)*(hq-hp) - (t.q.2-t.p.2)*(hr-hp))).resolve_left ne
  · apply (mul_eq_zero.mp (show t.cross*f (0,1) = 0 by
      unfold Triangle.cross
      linear_combination (t.q.1-t.p.1)*(hr-hp) - (t.r.1-t.p.1)*(hq-hp))).resolve_left ne

open MeasureTheory
open scoped ENNReal

private theorem nonempty_inside (t : Triangle) (ht : t.nondegenerate) : (interior t.region).Nonempty := by
  by_contra h
  have sub : t.region ⊆ frontier t.region := fun x hx =>
    ⟨subset_closure hx, fun hi => h ⟨x,hi⟩⟩
  have he := measure_mono_null sub ((convex_convexHull ℝ t.vertices).addHaar_frontier volume)
  rw [Triangle.region_volume] at he
  have hp : 0 < |t.cross| := abs_pos.mpr (sub_ne_zero.mpr ht)
  exact (ENNReal.ofReal_pos.mpr (half_pos hp)).ne' he

/-- Distinct tiles with disjoint interiors can meet a common outer support line
at at most one common point. A separating functional would otherwise have the
same kernel as the supporting functional and could not separate their interiors. -/
theorem shared_face_subsingleton (s t : Triangle) (hs : s.nondegenerate) (ht : t.nondegenerate)
    (hpack : Disjoint (interior s.region) (interior t.region)) (f : Point →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c : ℝ) (hsup : ∀ x ∈ s.region, f x ≤ c) (htup : ∀ x ∈ t.region, f x ≤ c) :
    ((s.region ∩ t.region) ∩ {x | f x = c}).Subsingleton := by
  have cvs : Convex ℝ s.region := convex_convexHull _ _
  have cvt : Convex ℝ t.region := convex_convexHull _ _
  obtain ⟨g,b,gs,gt⟩ := geometric_hahn_banach_open_open cvs.interior isOpen_interior
    cvt.interior isOpen_interior hpack
  have gs' {x} (hx : x ∈ s.region) : g x ≤ b := by
    apply closure_minimal (fun x hx => (gs x hx).le) (isClosed_Iic.preimage g.continuous)
    simpa [cvs.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside s hs)] using subset_closure hx
  have gt' {x} (hx : x ∈ t.region) : b ≤ g x := by
    apply closure_minimal (fun x hx => (gt x hx).le) (isClosed_Ici.preimage g.continuous)
    simpa [cvt.closure_interior_eq_closure_of_nonempty_interior (nonempty_inside t ht)] using subset_closure hx
  rintro x ⟨⟨hx₁,hx₂⟩,hfx⟩ y ⟨⟨hy₁,hy₂⟩,hfy⟩
  by_contra hxy
  have gx : g x = b := le_antisymm (gs' hx₁) (gt' hx₂)
  have gy : g y = b := le_antisymm (gs' hy₁) (gt' hy₂)
  obtain ⟨r,h⟩ := same_normal f g.toLinearMap hf (x-y) (sub_ne_zero.mpr hxy)
    (by rw [map_sub,hfx,hfy,sub_self]) (by change g (x-y) = 0; rw [map_sub,gx,gy,sub_self])
  have base : r*c = b := by rw [← hfx, ← h x]; exact gx
  rcases le_total 0 r with hpos|hneg
  · obtain ⟨v,hv⟩ := nonempty_inside t ht
    have he := mul_le_mul_of_nonneg_left (htup v (interior_subset hv)) hpos
    rw [← h v,base] at he
    exact (not_lt_of_ge he) (gt v hv)
  · obtain ⟨v,hv⟩ := nonempty_inside s hs
    have he := mul_le_mul_of_nonpos_left (hsup v (interior_subset hv)) hneg
    rw [← h v,base] at he
    exact (not_lt_of_ge he) (gs v hv)

private def slice (A B : Point) (s : Set Point) : Set ℝ :=
  AffineMap.lineMap A B ⁻¹' s

private theorem chord_length (a b : Point) (r s : ℝ) :
    sideLength (AffineMap.lineMap a b r) (AffineMap.lineMap a b s) =
      |s-r| * sideLength a b := by
  have sqn (p q : Point) : 0 ≤ squaredDistance p q := by unfold squaredDistance; positivity
  have e : squaredDistance (AffineMap.lineMap a b r) (AffineMap.lineMap a b s) =
      (s-r)^2 * squaredDistance a b := by
    simp only [AffineMap.lineMap_apply_module]
    change (((1-r)*a.1+r*b.1)-((1-s)*a.1+s*b.1))^2 +
      (((1-r)*a.2+r*b.2)-((1-s)*a.2+s*b.2))^2 =
      (s-r)^2*((a.1-b.1)^2+(a.2-b.2)^2)
    ring
  unfold sideLength
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem slice_len (a b p q : Point) (hab : a ≠ b)
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) :
    volume (slice a b (segment ℝ p q)) = ENNReal.ofReal (sideLength p q / sideLength a b) := by
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨r,_,rfl⟩ := hp
  obtain ⟨s,_,rfl⟩ := hq
  have src : slice a b (segment ℝ (AffineMap.lineMap a b r) (AffineMap.lineMap a b s)) = uIcc r s := by
    rw [slice, ← image_segment ℝ (AffineMap.lineMap a b) r s,
      Set.preimage_image_eq _ (AffineMap.lineMap_injective ℝ hab), segment_eq_uIcc]
  have hμ : volume (uIcc r s) = ENNReal.ofReal |s-r| := by
    rcases le_total r s with h|h
    · rw [uIcc_of_le h,Real.volume_Icc,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [uIcc_of_ge h,Real.volume_Icc,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [src,hμ,chord_length]
  have hn : 0 < sideLength a b := by
    apply Real.sqrt_pos.mpr
    unfold squaredDistance
    by_contra! hh
    have x : (a.1-b.1)^2 = 0 := by nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
    have y : (a.2-b.2)^2 = 0 := by nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
    exact hab (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp x)) (sub_eq_zero.mp (sq_eq_zero_iff.mp y)))
  congr 1
  field_simp [hn.ne']


private theorem triangle_face_cases (t : Triangle) (ht : t.nondegenerate) (f : Point →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c : ℝ) (hs : ∀ x ∈ t.region, f x ≤ c) :
    let S := t.region ∩ {x | f x = c}
    S.Subsingleton ∨ S = segment ℝ t.q t.r ∨ S = segment ℝ t.r t.p ∨ S = segment ℝ t.p t.q := by
  classical
  dsimp only
  have face := hull_support_line t.vertices f c (fun p hp => hs p (subset_convexHull ℝ t.vertices hp))
  change t.region ∩ {p | f p = c} = _ at face
  simp only [face]
  by_cases a : f t.p = c <;> by_cases b : f t.q = c <;> by_cases d : f t.r = c
  · exact False.elim (line_not_all_vertices t ht f hf c ⟨a,b,d⟩)
  · right; right; right
    rw [← convexHull_pair]
    congr 1
    ext x
    simp [Triangle.vertices]
    grind
  · right; right; left
    rw [← convexHull_pair]
    congr 1
    ext x
    simp [Triangle.vertices]
    grind
  · left
    have e : t.vertices ∩ {x | f x = c} = {t.p} := by
      ext x
      simp [Triangle.vertices]
      grind
    rw [e,convexHull_singleton]
    exact Set.subsingleton_singleton
  · right; left
    rw [← convexHull_pair]
    congr 1
    ext x
    simp [Triangle.vertices]
    grind
  · left
    have e : t.vertices ∩ {x | f x = c} = {t.q} := by
      ext x
      simp [Triangle.vertices]
      grind
    rw [e,convexHull_singleton]
    exact Set.subsingleton_singleton
  · left
    have e : t.vertices ∩ {x | f x = c} = {t.r} := by
      ext x
      simp [Triangle.vertices]
      grind
    rw [e,convexHull_singleton]
    exact Set.subsingleton_singleton
  · left
    have e : t.vertices ∩ {x | f x = c} = ∅ := by
      ext x
      simp [Triangle.vertices]
      grind
    rw [e,convexHull_empty]
    exact Set.subsingleton_empty

private theorem zero_measure_single {s : Set ℝ} (h : s.Subsingleton) : volume s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact measure_empty
  · exact measure_mono_null (fun y hy => Set.mem_singleton_iff.mpr (h hy hx)) (measure_singleton x)

private theorem aggregate_three {ι : Type*} (s : Finset ι) (l : ι → ℝ) (A B C : ℝ)
    (choices : ∀ i ∈ s, l i = 0 ∨ l i = A ∨ l i = B ∨ l i = C) :
    ∃ u v w : ℕ, ∑ i ∈ s, l i = (u:ℝ)*A+(v:ℝ)*B+(w:ℝ)*C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,v,w,h⟩ := ih (fun j hj => choices j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, h]
    rcases choices i (Finset.mem_insert_self _ _) with e|e|e|e
    · exact ⟨u,v,w,by rw [e,zero_add]⟩
    · exact ⟨u+1,v,w,by rw [e]; push_cast; ring⟩
    · exact ⟨u,v+1,w,by rw [e]; push_cast; ring⟩
    · exact ⟨u,v,w+1,by rw [e]; push_cast; ring⟩

/-- Assign the boundary length on a supplied exposed side to each triangle.
A tile has weight zero or the full length of a prototype side. Each particular
segment face has exactly its ordinary Euclidean length as its weight. -/
theorem side_inventory {m n : ℕ} (t : Triangle) (ht : t.nondegenerate)
    (p : Fin m → Triangle) (con : ∀ i, (p i).congruent t)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (p i).region) (interior (p j).region))
    (cover : (⋃ i, (p i).region) = polygon n)
    (a b : Point) (hab : a ≠ b) (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    (sup : ∀ x ∈ polygon n, f x ≤ c)
    (face : polygon n ∩ {x | f x=c} = segment ℝ a b) :
    ∃ weight : Fin m → ℝ, (∑ i, weight i) = sideLength a b ∧
      (∀ i, weight i = 0 ∨ weight i = sideLength t.q t.r ∨
        weight i = sideLength t.r t.p ∨ weight i = sideLength t.p t.q) ∧
      ∀ i x y, (p i).region ∩ {v | f v = c} = segment ℝ x y → weight i = sideLength x y := by
  classical
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap a b
  let S := fun i : Fin m => (p i).region ∩ {x | f x=c}
  let T := fun i : Fin m => L ⁻¹' S i
  let D := sideLength a b
  have pos : 0 < D := by
    apply Real.sqrt_pos.mpr
    by_contra! hh
    unfold squaredDistance at hh
    have x : (a.1-b.1)^2 = 0 := by nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
    have y : (a.2-b.2)^2 = 0 := by nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
    exact hab (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp x)) (sub_eq_zero.mp (sq_eq_zero_iff.mp y)))
  have inj : Function.Injective L := AffineMap.lineMap_injective ℝ hab
  have ins (i : Fin m) : (p i).region ⊆ polygon n := by
    rw [← cover]
    exact Set.subset_iUnion (fun j : Fin m => (p j).region) i
  have sup' (i : Fin m) := fun x (hx : x ∈ (p i).region) => sup x (ins i hx)
  have nd (i : Fin m) : (p i).nondegenerate := by
    apply sub_ne_zero.mp
    change (p i).cross ≠ 0
    intro h
    have e := abs_cross_of_congruent (con i)
    rw [h,abs_zero] at e
    exact (sub_ne_zero.mpr ht) (abs_eq_zero.mp e.symm)
  have own (i : Fin m) : S i ⊆ segment ℝ a b := by
    rw [← face]
    exact fun x hx => ⟨ins i hx.1,hx.2⟩
  have union : ⋃ i, T i = Icc (0:ℝ) 1 := by
    have cov : ⋃ i, S i = segment ℝ a b := by
      rw [← face,← cover]
      ext x
      simp [S,exists_and_right]
    change (⋃ i, L ⁻¹' S i) = _
    rw [← Set.preimage_iUnion,cov,segment_eq_image_lineMap]
    exact Set.preimage_image_eq _ inj
  have meas (i : Fin m) : NullMeasurableSet (T i) volume := by
    have hS : S i = convexHull ℝ ((p i).vertices ∩ {x | f x=c}) :=
      hull_support_line _ f c (fun v hv => sup' i v (subset_convexHull ℝ _ hv))
    exact (show Convex ℝ (T i) by
      change Convex ℝ (L ⁻¹' S i)
      rw [hS]
      exact (convex_convexHull ℝ _).affine_preimage L).nullMeasurableSet volume
  have hd : Pairwise (fun i j => AEDisjoint volume (T i) (T j)) := by
    intro i j hij
    apply zero_measure_single
    rintro x ⟨xi,xj⟩ y ⟨yi,yj⟩
    apply inj
    exact shared_face_subsingleton (p i) (p j) (nd i) (nd j) (pack i j hij)
      f hf c (sup' i) (sup' j) ⟨⟨xi.1,xj.1⟩,xi.2⟩ ⟨⟨yi.1,yj.1⟩,yi.2⟩
  have sum : ∑ i, volume (T i) = 1 := by
    have e := measure_iUnion₀ hd meas
    rw [union,Real.volume_Icc,tsum_fintype] at e
    simpa using e.symm
  have finite (i : Fin m) : volume (T i) ≠ ⊤ := by
    have hi := Finset.single_le_sum (f := fun j => volume (T j)) (fun _ _ => zero_le) (Finset.mem_univ i)
    rw [sum] at hi
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hi
  have realSum := congrArg ENNReal.toReal sum
  rw [ENNReal.toReal_sum (fun i _ => finite i),ENNReal.toReal_one] at realSum
  let weight (i : Fin m) := (volume (T i)).toReal*D
  have calcEdge (i : Fin m) (x y : Point) (e : S i = segment ℝ x y) : weight i = sideLength x y := by
    have hx := own i (e.symm ▸ left_mem_segment ℝ x y)
    have hy := own i (e.symm ▸ right_mem_segment ℝ x y)
    have hS : T i = slice a b (segment ℝ x y) := congrArg (fun X : Set Point => L ⁻¹' X) e
    dsimp only [weight]
    have hxy : 0 ≤ sideLength x y := Real.sqrt_nonneg _
    rw [hS, slice_len a b x y hab hx hy, ENNReal.toReal_ofReal (div_nonneg hxy pos.le)]
    exact div_mul_cancel₀ _ pos.ne'
  have choose (i : Fin m) : weight i = 0 ∨ weight i = sideLength t.q t.r ∨
      weight i = sideLength t.r t.p ∨ weight i = sideLength t.p t.q := by
    have ⟨h₁,h₂,h₃⟩ := con i
    rcases triangle_face_cases (p i) (nd i) f hf c (sup' i) with one|e|e|e
    · left
      have single : (T i).Subsingleton := fun _ hx _ hy => inj (one hx hy)
      simp [weight,zero_measure_single single]
    · exact Or.inr (Or.inl ((calcEdge i _ _ e).trans (congrArg Real.sqrt h₁)))
    · exact Or.inr (Or.inr (Or.inl ((calcEdge i _ _ e).trans (congrArg Real.sqrt h₂))))
    · exact Or.inr (Or.inr (Or.inr ((calcEdge i _ _ e).trans (congrArg Real.sqrt h₃))))
  refine ⟨weight,?_,choose,calcEdge⟩
  dsimp [weight]
  rw [← Finset.sum_mul,realSum,one_mul]

/-- An entire exposed side of any finite congruent tiling has length equal to
a nonnegative integer combination of the three prototype side lengths. Tiles
may meet at T-junctions. Intersections of different closed tiles with the
outer support have at most one common point and hence zero chord length. -/
theorem whole_side_counts (n : ℕ) (t : Triangle) (ht : t.nondegenerate) (tiling : Tiles n t)
    (a b : Point) (hab : a ≠ b) (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    (sup : ∀ x ∈ polygon n, f x ≤ c)
    (face : polygon n ∩ {x | f x = c} = segment ℝ a b) :
    ∃ u v w : ℕ, sideLength a b = (u:ℝ)*sideLength t.q t.r +
      (v:ℝ)*sideLength t.r t.p + (w:ℝ)*sideLength t.p t.q := by
  obtain ⟨m,_,p,con,pack,cover⟩ := tiling
  obtain ⟨weight,sum,choice,_⟩ := side_inventory t ht p con pack cover a b hab f hf c sup face
  obtain ⟨u,v,w,he⟩ := aggregate_three Finset.univ weight (sideLength t.q t.r)
    (sideLength t.r t.p) (sideLength t.p t.q) (fun i _ => choice i)
  exact ⟨u,v,w,sum.symm.trans he⟩

/-- Transfer a positive integer combination of actual prototype side lengths
to the ordered key angles. Equal side lengths may use either matching label. -/
theorem relabel_side_counts (t : Triangle) (k : Key) (ht : t.nondegenerate)
    (perm : t.angles.Perm k.angles) (D : ℝ) (hD : 0 < D) (u v w : ℕ)
    (edge : D = (u:ℝ)*sideLength t.q t.r + (v:ℝ)*sideLength t.r t.p + (w:ℝ)*sideLength t.p t.q) :
    ∃ i j l : ℕ, 0 < i+j+l ∧
      D = t.sineScale * ((i:ℝ)*Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ)) +
        (j:ℝ)*Real.sin (Real.pi*(k.b:ℝ)/(k.denominator:ℝ)) +
        (l:ℝ)*Real.sin (Real.pi*(k.c:ℝ)/(k.denominator:ℝ))) := by
  let A := Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ))
  let B := Real.sin (Real.pi*(k.b:ℝ)/(k.denominator:ℝ))
  let C := Real.sin (Real.pi*(k.c:ℝ)/(k.denominator:ℝ))
  have assign (z : ℝ) (hz : z ∈ t.angles) (count : ℕ) :
      ∃ i j l : ℕ, i+j+l=count ∧
        (count:ℝ)*Real.sin (Real.pi*z) = (i:ℝ)*A+(j:ℝ)*B+(l:ℝ)*C := by
    have keymem : Real.sin (Real.pi*z) ∈ k.angles.map (fun a => Real.sin (Real.pi*a)) :=
      List.mem_map.mpr ⟨z, perm.mem_iff.mp hz, rfl⟩
    have opts : Real.sin (Real.pi*z)=A ∨ Real.sin (Real.pi*z)=B ∨ Real.sin (Real.pi*z)=C := by
      simpa [A,B,C,Key.angles,Key.rationals,mul_div_assoc] using keymem
    rcases opts with h|h|h
    · exact ⟨count,0,0,by simp,by simp [h]⟩
    · exact ⟨0,count,0,by simp,by simp [h]⟩
    · exact ⟨0,0,count,by simp,by simp [h]⟩
  obtain ⟨i,j,l,nu,hu⟩ := assign _ (by simp [Triangle.angles] : angleAt t.p t.q t.r ∈ t.angles) u
  obtain ⟨i',j',l',nv,hv⟩ := assign _ (by simp [Triangle.angles] : angleAt t.q t.r t.p ∈ t.angles) v
  obtain ⟨i'',j'',l'',nw,hw⟩ := assign _ (by simp [Triangle.angles] : angleAt t.r t.p t.q ∈ t.angles) w
  have nonzero : 0 < u+v+w := by
    by_contra! h
    have a : u=0 := by omega
    have b : v=0 := by omega
    have c : w=0 := by omega
    simp [a,b,c] at edge
    linarith
  refine ⟨i+i'+i'',j+j'+j'',l+l'+l'',by omega,?_⟩
  obtain ⟨_,h₁,h₂,h₃,_⟩ := t.sineScale_spec ht
  rw [edge, ← h₁, ← h₂, ← h₃]
  change _ = t.sineScale * (((i+i'+i'' : ℕ):ℝ)*A+((j+j'+j'' : ℕ):ℝ)*B+((l+l'+l'' : ℕ):ℝ)*C)
  push_cast
  linear_combination t.sineScale * hu + t.sineScale * hv + t.sineScale * hw

/-- Use a particular strictly longer tile face when summing the boundary.
This retains a positive count among the last two angle labels. -/
theorem marked_side_counts {m : ℕ} (k : Key) (t : Triangle) (ht : t.nondegenerate)
    (perm : t.angles.Perm k.angles) (p : Fin m → Triangle) (con : ∀ i, (p i).congruent t)
    (pack : ∀ i j, i ≠ j → Disjoint (interior (p i).region) (interior (p j).region))
    (cover : (⋃ i, (p i).region) = polygon k.sides)
    (a b : Point) (hab : a ≠ b) (f : Point →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    (sup : ∀ x ∈ polygon k.sides, f x ≤ c) (face : polygon k.sides ∩ {x | f x=c} = segment ℝ a b)
    (j : Fin m) (x y : Point) (tileSide : (p j).region ∩ {v | f v=c} = segment ℝ x y)
    (long : t.sineScale * Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ)) < sideLength x y)
    (nonneg : 0 ≤ t.sineScale * Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ))) :
    ∃ u v w : ℕ, 0 < v+w ∧ sideLength a b = t.sineScale *
      ((u:ℝ)*Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ)) +
       (v:ℝ)*Real.sin (Real.pi*(k.b:ℝ)/(k.denominator:ℝ)) +
       (w:ℝ)*Real.sin (Real.pi*(k.c:ℝ)/(k.denominator:ℝ))) := by
  classical
  let A := t.sineScale*Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ))
  let B := t.sineScale*Real.sin (Real.pi*(k.b:ℝ)/(k.denominator:ℝ))
  let C := t.sineScale*Real.sin (Real.pi*(k.c:ℝ)/(k.denominator:ℝ))
  obtain ⟨weight,sum,choice,full⟩ := side_inventory t ht p con pack cover a b hab f hf c sup face
  have labels (z : ℝ) (hz : z ∈ t.angles) : t.sineScale*Real.sin (Real.pi*z) = A ∨
      t.sineScale*Real.sin (Real.pi*z) = B ∨ t.sineScale*Real.sin (Real.pi*z) = C := by
    have h : t.sineScale*Real.sin (Real.pi*z) ∈ k.angles.map (fun r => t.sineScale*Real.sin (Real.pi*r)) :=
      List.mem_map.mpr ⟨z,perm.mem_iff.mp hz,rfl⟩
    simpa [A,B,C,Key.angles,Key.rationals,mul_div_assoc] using h
  obtain ⟨_,h₁,h₂,h₃,_⟩ := t.sineScale_spec ht
  have choices (i : Fin m) : weight i = 0 ∨ weight i = A ∨ weight i = B ∨ weight i = C := by
    rcases choice i with e|e|e|e
    · exact Or.inl e
    · rw [e,← h₁]; exact Or.inr (labels _ (by simp [Triangle.angles]))
    · rw [e,← h₂]; exact Or.inr (labels _ (by simp [Triangle.angles]))
    · rw [e,← h₃]; exact Or.inr (labels _ (by simp [Triangle.angles]))
  have mark : A < weight j := (full j x y tileSide).symm ▸ long
  obtain ⟨u,v,w,rest⟩ := aggregate_three (Finset.univ.erase j) weight A B C (fun i _ => choices i)
  have combine := Finset.sum_erase_add (s := Finset.univ) weight (Finset.mem_univ j)
  rw [rest,sum] at combine
  rcases choices j with h|h|h|h
  · exact False.elim ((not_lt_of_ge nonneg) (h ▸ mark))
  · exact False.elim ((ne_of_lt mark) h.symm)
  · refine ⟨u,v+1,w,by omega,?_⟩
    rw [h] at combine
    push_cast
    dsimp [A,B,C] at combine
    linear_combination -combine
  · refine ⟨u,v,w+1,by omega,?_⟩
    rw [h] at combine
    push_cast
    dsimp [A,B,C] at combine
    linear_combination -combine

end RegularPolygonTiling
