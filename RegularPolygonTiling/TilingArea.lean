module

public import RegularPolygonTiling.Geometry

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

open Set MeasureTheory
open scoped Pointwise ENNReal BigOperators

/-- Signed determinant of the two edge vectors based at the first vertex. -/
def Triangle.cross (t : Triangle) : ℝ :=
  (t.q.1 - t.p.1) * (t.r.2 - t.p.2) - (t.q.2 - t.p.2) * (t.r.1 - t.p.1)

private def reference : Triangle := ⟨(0,0), (1,0), (0,1)⟩

private def coords : (Fin 2 → ℝ) ≃ₗ[ℝ] Point where
  toFun x := (x 0, x 1)
  invFun x := ![x.1, x.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def edgeMatrix (t : Triangle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![t.q.1-t.p.1, t.r.1-t.p.1; t.q.2-t.p.2, t.r.2-t.p.2]

private def edgeMap (t : Triangle) : Point →ₗ[ℝ] Point :=
  coords.toLinearMap ∘ₗ (edgeMatrix t).toLin' ∘ₗ coords.symm.toLinearMap

private theorem edge_apply (t : Triangle) (x : Point) :
    edgeMap t x = ((t.q.1-t.p.1)*x.1 + (t.r.1-t.p.1)*x.2,
      (t.q.2-t.p.2)*x.1 + (t.r.2-t.p.2)*x.2) := by
  ext <;> simp [edgeMap, coords, edgeMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem region_image (t : Triangle) :
    t.region = t.p +ᵥ (edgeMap t '' reference.region) := by
  rw [Triangle.region, Triangle.region, (edgeMap t).image_convexHull, ← convexHull_vadd]
  congr 1
  change {t.p, t.q, t.r} = (fun x : Point => t.p + x) '' (edgeMap t '' {(0,0), (1,0), (0,1)})
  have e₀ : t.p + edgeMap t (0,0) = t.p := by
    ext <;> simp [edge_apply]
  have e₁ : t.p + edgeMap t (1,0) = t.q := by
    ext <;> simp [edge_apply] <;> ring
  have e₂ : t.p + edgeMap t (0,1) = t.r := by
    ext <;> simp [edge_apply] <;> ring
  simp only [Set.image_insert_eq, Set.image_singleton, e₀, e₁, e₂]

private theorem region_scale (t : Triangle) :
    volume t.region = ENNReal.ofReal |t.cross| * volume reference.region := by
  rw [region_image, measure_vadd, Measure.addHaar_image_linearMap]
  have det : LinearMap.det (edgeMap t) = t.cross := by
    change LinearMap.det (coords.toLinearMap ∘ₗ (edgeMatrix t).toLin' ∘ₗ coords.symm.toLinearMap) = _
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two]
    unfold Triangle.cross edgeMatrix
    simp <;> ring
  rw [det]

private theorem reference_set :
    reference.region = {p : Point | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc 0 (1-p.1)} := by
  let S : Set Point := {p | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc 0 (1-p.1)}
  have cv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨hx₀,hx₁⟩,⟨hx₂,hx₃⟩⟩ := hx
    obtain ⟨⟨hy₀,hy₁⟩,⟨hy₂,hy₃⟩⟩ := hy
    change (0 ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ 1) ∧
      (0 ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ 1-(a*x.1+b*y.1))
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx₁), mul_nonneg hb (sub_nonneg.mpr hy₁)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx₃), mul_nonneg hb (sub_nonneg.mpr hy₃)]
  apply Set.Subset.antisymm
  · apply convexHull_min _ cv
    simp [reference, S]
  · rintro ⟨x,y⟩ ⟨⟨hx,_⟩,⟨hy,hs⟩⟩
    apply mem_convexHull_of_exists_fintype (![1-x-y,x,y] : Fin 3 → ℝ)
      (![(0,0),(1,0),(0,1)] : Fin 3 → Point)
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ] <;> ring
    · intro i; fin_cases i <;> simp [reference]
    · apply Prod.ext <;> simp [Fin.sum_univ_succ]

private theorem reference_volume : volume reference.region = ENNReal.ofReal (1/2 : ℝ) := by
  let f := fun _ : ℝ => (0:ℝ)
  let g := fun t : ℝ => 1-t
  let I := Icc (0:ℝ) 1
  have cf : Continuous f := continuous_const
  have cg : Continuous g := continuous_const.sub continuous_id
  have hset := measurableSet_region_between_cc cf.measurable cg.measurable (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  have ho := measurableSet_regionBetween cf.measurable cg.measurable (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  rw [reference_set, Measure.volume_eq_prod]
  have hmeasure :
      (volume.prod volume) {p : Point | p.1 ∈ I ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
        (volume.prod volume) (regionBetween f g I) := by
    rw [Measure.prod_apply hset, Measure.prod_apply ho]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ I
    · simp [Set.preimage, regionBetween, hx, Real.volume_Icc, Real.volume_Ioo]
    · simp [Set.preimage, regionBetween, hx]
  change (volume.prod volume) {p : Point | p.1 ∈ I ∧ p.2 ∈ Icc (f p.1) (g p.1)} = _
  rw [hmeasure, volume_regionBetween_eq_integral (cf.integrableOn_Icc) (cg.integrableOn_Icc)
    measurableSet_Icc (fun x hx => sub_nonneg.mpr hx.2)]
  congr 1
  change (∫ y in Icc (0:ℝ) 1, ((1-y)-0)) = 1/2
  simp only [sub_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Lebesgue area of a closed Cartesian triangle, including degenerate ones. -/
theorem Triangle.region_volume (t : Triangle) :
    volume t.region = ENNReal.ofReal (|t.cross| / 2) := by
  rw [region_scale, reference_volume, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- The squared determinant is Heron's symmetric polynomial in the squared side lengths. -/
theorem Triangle.cross_sq (t : Triangle) :
    4*t.cross^2 = 2*(squaredDistance t.q t.r*squaredDistance t.r t.p +
      squaredDistance t.r t.p*squaredDistance t.p t.q + squaredDistance t.p t.q*squaredDistance t.q t.r) -
      (squaredDistance t.q t.r)^2 - (squaredDistance t.r t.p)^2 - (squaredDistance t.p t.q)^2 := by
  unfold Triangle.cross squaredDistance
  ring

/-- Labelled side-side-side congruence preserves the absolute determinant. -/
theorem abs_cross_of_congruent {s t : Triangle} (h : s.congruent t) :
    |s.cross| = |t.cross| := by
  obtain ⟨a,b,c⟩ := h
  have he := s.cross_sq
  rw [a,b,c, ← t.cross_sq] at he
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)

/-- The Lebesgue area of a finite union of closed triangles is additive if their
interiors are pairwise disjoint. Shared edges and vertices require no incidence hypotheses. -/
theorem triangle_union_volume {m : ℕ} (t : Fin m → Triangle)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (t i).region) (interior (t j).region)) :
    volume (⋃ i, (t i).region) = ∑ i, volume (t i).region := by
  have cv (i : Fin m) : Convex ℝ (t i).region := convex_convexHull _ _
  have hf (i : Fin m) : volume (frontier (t i).region) = 0 :=
    (cv i).addHaar_frontier volume
  have hpair : Pairwise (fun i j => AEDisjoint volume (t i).region (t j).region) := by
    intro i j hne
    apply measure_mono_null (t := frontier (t i).region ∪ frontier (t j).region)
    · rintro x ⟨hi,hj⟩
      by_cases h : x ∈ interior (t i).region
      · exact Or.inr ⟨subset_closure hj, fun hh => Set.disjoint_left.mp (hd i j hne) h hh⟩
      · exact Or.inl ⟨subset_closure hi,h⟩
    · exact measure_union_null (hf i) (hf j)
  simpa only [tsum_fintype] using (measure_iUnion₀ hpair (fun i => (cv i).nullMeasurableSet volume))

/-- Every actual congruent tiling supplies its positive tile multiplicity and
the exact sum of the Lebesgue areas, given by the determinant of the prototype. -/
theorem tiles_volume (n : ℕ) (t : Triangle) (ht : Tiles n t) :
    ∃ m : ℕ, 0 < m ∧ volume (polygon n) = ENNReal.ofReal ((m:ℝ)*|t.cross|/2) := by
  obtain ⟨m,hm,pieces,hcon,hd,hu⟩ := ht
  refine ⟨m,hm,?_⟩
  rw [← hu, triangle_union_volume pieces hd]
  have eqC (i : Fin m) : volume (pieces i).region = ENNReal.ofReal (|t.cross|/2) := by
    rw [Triangle.region_volume, abs_cross_of_congruent (hcon i)]
  simp only [eqC, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (m:ℝ)*|t.cross|/2 = (m:ℝ)*(|t.cross|/2) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]


/-- Euclidean length in the Cartesian coordinates of the tiling model. -/
def sideLength (p q : Point) : ℝ := Real.sqrt (squaredDistance p q)

private theorem length_symm (p q : Point) : sideLength p q = sideLength q p := by
  unfold sideLength
  congr 1
  unfold squaredDistance
  ring

private theorem positive_squares (x y u v : ℝ) (h : x*v-y*u ≠ 0) : 0 < x^2+y^2 := by
  by_contra! hh
  have hx : x^2 = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
  have hy : y^2 = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
  have hx' : x = 0 := (sq_eq_zero_iff).mp hx
  have hy' : y = 0 := (sq_eq_zero_iff).mp hy
  exact h (by rw [hx',hy']; ring)

private theorem cross_ne (t : Triangle) (h : t.nondegenerate) : t.cross ≠ 0 :=
  sub_ne_zero.mpr h

private theorem ordered_edges (t : Triangle) (hn : t.nondegenerate) :
    0 < sideLength t.p t.q ∧ 0 < sideLength t.p t.r := by
  have h := cross_ne t hn
  have h₁ := positive_squares _ _ _ _ h
  have h' : (t.r.1-t.p.1)*(t.q.2-t.p.2) - (t.r.2-t.p.2)*(t.q.1-t.p.1) ≠ 0 := by
    intro he; apply h; unfold Triangle.cross; linarith [he]
  have h₂ := positive_squares _ _ _ _ h'
  constructor <;> apply Real.sqrt_pos.mpr <;> unfold squaredDistance <;> nlinarith

private theorem sine_first (t : Triangle) (hn : t.nondegenerate) :
    Real.sin (Real.pi * angleAt t.p t.q t.r) =
      |t.cross| / (sideLength t.p t.q * sideLength t.p t.r) := by
  let a := sideLength t.p t.q
  let b := sideLength t.p t.r
  let dot := (t.q.1-t.p.1)*(t.r.1-t.p.1)+(t.q.2-t.p.2)*(t.r.2-t.p.2)
  obtain ⟨ha,hb⟩ := ordered_edges t hn
  have hgram : (a*b)^2 = dot^2 + t.cross^2 := by
    dsimp [a,b,sideLength]
    rw [mul_pow, Real.sq_sqrt (by unfold squaredDistance; positivity),
      Real.sq_sqrt (by unfold squaredDistance; positivity)]
    unfold squaredDistance Triangle.cross
    dsimp [dot]
    ring
  have hden : (a*b)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha.ne' hb.ne')
  have he : 1 - (dot/(a*b))^2 = (|t.cross|/(a*b))^2 := by
    rw [div_pow,div_pow,sq_abs,sub_eq_iff_eq_add,← add_div,add_comm,← hgram,div_self hden]
  change Real.sin (Real.pi*(Real.arccos (dot/(a*b))/Real.pi)) = _
  rw [show Real.pi*(Real.arccos (dot/(a*b))/Real.pi) = Real.arccos (dot/(a*b)) by field_simp [Real.pi_ne_zero], Real.sin_arccos, he]
  exact Real.sqrt_sq (div_nonneg (abs_nonneg _) (mul_pos ha hb).le)

private def rotateT (t : Triangle) : Triangle := ⟨t.q,t.r,t.p⟩

private theorem cross_rotate (t : Triangle) : (rotateT t).cross = t.cross := by
  unfold rotateT Triangle.cross
  ring

private theorem nondegenerate_rotate (t : Triangle) (h : t.nondegenerate) : (rotateT t).nondegenerate := by
  apply sub_ne_zero.mp
  change (rotateT t).cross ≠ 0
  rw [cross_rotate]
  exact cross_ne t h

/-- The common side-length multiplier in the sine rule, equal to the three
side lengths multiplied together and divided by twice the unsigned area. -/
def Triangle.sineScale (t : Triangle) : ℝ :=
  sideLength t.q t.r * sideLength t.r t.p * sideLength t.p t.q / |t.cross|

/-- The common scale is positive, each side equals its scale times its opposite
sine, and the product of all three sines times the squared scale is twice the area. -/
theorem Triangle.sineScale_spec (t : Triangle) (hn : t.nondegenerate) :
    0 < t.sineScale ∧
    t.sineScale * Real.sin (Real.pi*angleAt t.p t.q t.r) = sideLength t.q t.r ∧
    t.sineScale * Real.sin (Real.pi*angleAt t.q t.r t.p) = sideLength t.r t.p ∧
    t.sineScale * Real.sin (Real.pi*angleAt t.r t.p t.q) = sideLength t.p t.q ∧
    t.sineScale^2 * (Real.sin (Real.pi*angleAt t.p t.q t.r) *
      Real.sin (Real.pi*angleAt t.q t.r t.p) * Real.sin (Real.pi*angleAt t.r t.p t.q)) = |t.cross| := by
  let a := sideLength t.q t.r
  let b := sideLength t.r t.p
  let c := sideLength t.p t.q
  let D := |t.cross|
  have hd : 0 < D := abs_pos.mpr (cross_ne t hn)
  have hc : 0 < c := (ordered_edges t hn).1
  have hb : 0 < b := by rw [show b = sideLength t.p t.r from length_symm _ _]; exact (ordered_edges t hn).2
  have ha : 0 < a := (ordered_edges (rotateT t) (nondegenerate_rotate t hn)).1
  have A := sine_first t hn
  have B := sine_first (rotateT t) (nondegenerate_rotate t hn)
  have C := sine_first (rotateT (rotateT t)) (nondegenerate_rotate _ (nondegenerate_rotate _ hn))
  rw [cross_rotate] at B
  rw [cross_rotate,cross_rotate] at C
  change Real.sin (Real.pi*angleAt t.p t.q t.r) = D / (c * sideLength t.p t.r) at A
  change Real.sin (Real.pi*angleAt t.q t.r t.p) = D / (a * sideLength t.q t.p) at B
  change Real.sin (Real.pi*angleAt t.r t.p t.q) = D / (b * sideLength t.r t.q) at C
  rw [length_symm t.p t.r] at A
  rw [length_symm t.q t.p] at B
  rw [length_symm t.r t.q] at C
  have hs : t.sineScale = a*b*c/D := rfl
  rw [A,B,C,hs]
  change 0 < a*b*c/D ∧ (a*b*c/D)*(D/(c*b)) = a ∧ (a*b*c/D)*(D/(a*c)) = b ∧
    (a*b*c/D)*(D/(b*a)) = c ∧ (a*b*c/D)^2*(D/(c*b)*(D/(a*c))*(D/(b*a))) = D
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> field_simp [ha.ne',hb.ne',hc.ne',hd.ne'] <;> ring

/-- Relabelling the three corners preserves the product of the sines of the
angles, including when two or three angles coincide. -/
theorem sineProduct_perm (t : Triangle) (k : Key) (h : t.angles.Perm k.angles) :
    Real.sin (Real.pi * angleAt t.p t.q t.r) * Real.sin (Real.pi * angleAt t.q t.r t.p) *
      Real.sin (Real.pi * angleAt t.r t.p t.q) =
    Real.sin (Real.pi * (k.a : ℝ) / (k.denominator : ℝ)) *
      Real.sin (Real.pi * (k.b : ℝ) / (k.denominator : ℝ)) *
      Real.sin (Real.pi * (k.c : ℝ) / (k.denominator : ℝ)) := by
  have hp := (h.map (fun v : ℝ => Real.sin (Real.pi * v))).prod_eq
  simpa only [Triangle.angles, Key.angles, Key.rationals, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Rat.cast_div, Rat.cast_natCast,
    mul_div_assoc, mul_assoc] using hp

end RegularPolygonTiling
