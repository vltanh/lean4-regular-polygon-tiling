module

public import RegularPolygonTiling.FanGeometry

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

open Fan

/-- The ith triangle in the centre fan, with the wrapped endpoint at angle 2π. -/
def sectorTile (n : ℕ) (i : Fin n) := triangle (vertex n i.val) (vertex n (i.val+1))

namespace Fan

private theorem full_turn (n : ℕ) (hn : 3 ≤ n) : start n n = 2 * Real.pi :=
  (step_bounds n hn).2.2

theorem polygon_eq (n : ℕ) :
    polygon n = convexHull ℝ (Set.range (fun i : Fin n => vertex n i.val)) := by
  unfold polygon vertex start halfStep
  congr 1
  congr 1
  funext i
  change ray (2*Real.pi*(i.val:ℝ)/(n:ℝ)) = ray ((i.val:ℝ)*(2*(Real.pi/(n:ℝ))))
  congr 1
  ring

private theorem vertex_mem {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n) : vertex n j ∈ polygon n := by
  rw [polygon_eq]
  apply subset_convexHull
  rcases lt_or_eq_of_le hj with h | he
  · exact ⟨⟨j,h⟩,rfl⟩
  · subst j
    refine ⟨⟨0, by omega⟩, ?_⟩
    change ray (start n 0) = ray (start n n)
    rw [full_turn n hn]
    simp [start, ray]

private theorem centre_mem (n : ℕ) (hn : 3 ≤ n) : (0 : Point) ∈ polygon n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let z : ℂ := Complex.exp (2*(Real.pi : ℂ)*Complex.I/(n:ℂ))
  have prim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (by omega)
  have powers (i : ℕ) : z^i = (Real.cos (start n i) : ℂ) + (Real.sin (start n i) : ℂ)*Complex.I := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have e : (i:ℂ)*(2*(Real.pi : ℂ)*Complex.I/(n:ℂ)) = (start n i : ℂ)*Complex.I := by
      unfold start halfStep
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have sumz := prim.geom_sum_eq_zero (by omega : 1 < n)
  have realSum := congrArg Complex.re sumz
  have imagSum := congrArg Complex.im sumz
  simp [Complex.re_sum,powers] at realSum
  simp [Complex.im_sum,powers] at imagSum
  have sumv : (∑ i ∈ Finset.range n, vertex n i) = (0 : Point) := by
    apply Prod.ext
    · simpa [Prod.fst_sum, vertex, ray, Complex.cos_ofReal_re] using realSum
    · simpa [Prod.snd_sum, vertex, ray, Complex.sin_ofReal_re] using imagSum
  have hc : Convex ℝ (polygon n) := by rw [polygon_eq]; exact convex_convexHull _ _
  have hmem := hc.sum_mem (t := Finset.range n) (w := fun _ : ℕ => 1/(n:ℝ)) (z := vertex n)
    (fun _ _ => by positivity) (by simp [hn0, nsmul_eq_mul])
    (fun i hi => vertex_mem hn (Finset.mem_range.mp hi).le)
  simpa [← Finset.smul_sum, sumv] using hmem

theorem support_poly {n : ℕ} (hn : 3 ≤ n) (i : Fin n) {x : Point} (hx : x ∈ polygon n) :
    dot (normal n i.val) x ≤ Real.cos (halfStep n) := by
  rw [polygon_eq] at hx
  have hc : Convex ℝ {p : Point | dot (normal n i.val) p ≤ Real.cos (halfStep n)} := by
    change Convex ℝ ((dot (normal n i.val) : Point → ℝ) ⁻¹' Set.Iic (Real.cos (halfStep n)))
    exact (convex_Iic _).linear_preimage _
  exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact chord_support hn i j) hc hx

private theorem adjacent_normals {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (∃ j : Fin n, normal n j.val = ray (start n i.val - halfStep n)) ∧
    (∃ j : Fin n, normal n j.val = ray (start n (i.val+1) + halfStep n)) := by
  have turn := (step_bounds n hn).2.2
  constructor
  · by_cases hi : i.val = 0
    · refine ⟨⟨n-1,by omega⟩,?_⟩
      rw [normal,hi,show start n 0 = 0 by simp [start],zero_sub]
      rw [← ray_period (-halfStep n)]
      congr 1
      unfold start
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith [show ((n:ℝ)-1)*(2*halfStep n) = (n:ℝ)*(2*halfStep n)-2*halfStep n by ring]
    · refine ⟨⟨i.val-1, by omega⟩,?_⟩
      unfold normal start
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
      ring
  · by_cases hi : i.val+1 < n
    · refine ⟨⟨i.val+1,hi⟩,?_⟩
      rfl
    · have he : i.val+1 = n := by omega
      refine ⟨⟨0,by omega⟩,?_⟩
      rw [he, full_turn n hn]
      rw [show 2*Real.pi + halfStep n = halfStep n + 2*Real.pi by ring, ray_period]
      simp [normal,start]

private theorem adjacent_scores (t h : ℝ) (x : Point) :
    dot (ray (t+h)) x - dot (ray (t-h)) x = 2*Real.sin h*det (ray t) x ∧
    dot (ray (t-h)) x - dot (ray (t+h)) x = 2*Real.sin h*det x (ray t) := by
  constructor <;> simp [dot,ray,det,Real.sin_add,Real.sin_sub,Real.cos_add,Real.cos_sub] <;> ring

private theorem maximizing_sector {n : ℕ} (hn : 3 ≤ n) {x : Point} (hx : x ∈ polygon n) :
    ∃ i : Fin n, x ∈ (sectorTile n i).region := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i, _, best⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => dot (normal n j.val) x) Finset.univ_nonempty
  obtain ⟨hh, hu, _⟩ := step_bounds n hn
  let h := halfStep n
  let A := vertex n i.val
  let B := vertex n (i.val+1)
  let D := det A B
  have hD : 0 < D := by
    change 0 < det (ray _) (ray _)
    rw [det_ray, start_succ, add_sub_cancel_left]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hu
  have hs : 0 < 2*Real.sin h := by
    have := Real.sin_pos_of_pos_of_lt_pi hh (by linarith : halfStep n < Real.pi)
    dsimp [h]; linarith
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := adjacent_normals hn i
  have left := best j (Finset.mem_univ _)
  have right := best k (Finset.mem_univ _)
  rw [hj] at left
  rw [hk] at right
  have signB : 0 ≤ det A x := by
    have e := (adjacent_scores (start n i.val) h x).1
    have nn : 0 ≤ 2*Real.sin h * det A x := by
      change 0 ≤ 2*Real.sin h * det (ray (start n i.val)) x
      rw [← e]; exact sub_nonneg.mpr left
    exact nonneg_of_mul_nonneg_right nn hs
  have signA : 0 ≤ det x B := by
    have e := (adjacent_scores (start n (i.val+1)) h x).2
    have ep : ray (start n (i.val+1)-h) = normal n i.val := by
      unfold normal
      rw [start_succ]
      congr 1
      dsimp [h]
      ring
    have nn : 0 ≤ 2*Real.sin h * det x B := by
      change 0 ≤ 2*Real.sin h * det x (ray (start n (i.val+1)))
      rw [← e,ep]; exact sub_nonneg.mpr right
    exact nonneg_of_mul_nonneg_right nn hs
  let a := det x B / D
  let b := det A x / D
  have expand : x = a • A + b • B := by
    apply Prod.ext
    · change x.1 = det x B / D * A.1 + det A x / D * B.1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (eq_div_iff hD.ne').mpr
      dsimp [D, det]
      ring
    · change x.2 = det x B / D * A.2 + det A x / D * B.2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (eq_div_iff hD.ne').mpr
      dsimp [D, det]
      ring
  have hsupp := support_poly hn i hx
  rw [expand, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (edge_projections n i.val).1, (edge_projections n i.val).2] at hsupp
  have hcos : 0 < Real.cos (halfStep n) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨i,(barycentric A B x).2 ⟨a,b,div_nonneg signA hD.le,div_nonneg signB hD.le,?_,expand⟩⟩
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) hcos]

private theorem support_next {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    dot (normal n i.val) (vertex n (j.val+1)) ≤ Real.cos (halfStep n) :=
  support_poly hn i (vertex_mem hn (by omega))

private theorem sector_wins {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (x : Point) (hx : x ∈ (sectorTile n i).region) :
    dot (normal n j.val) x ≤ dot (normal n i.val) x := by
  obtain ⟨s,t,hs,ht,_,rfl⟩ := (barycentric _ _ x).1 hx
  simp only [map_add,map_smul, smul_eq_mul, (edge_projections n i.val).1,(edge_projections n i.val).2]
  exact add_le_add (mul_le_mul_of_nonneg_left (chord_support hn j i) hs)
    (mul_le_mul_of_nonneg_left (support_next hn j i) ht)

private theorem cos_short {t : ℝ} (hp : 0 < t) (hu : t < 2*Real.pi) : Real.cos t < 1 := by
  by_cases he : t ≤ Real.pi
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) he hp
  · rw [← Real.cos_two_pi_sub t]
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) (by linarith : 2*Real.pi-t ≤ Real.pi) (sub_pos.mpr hu)

private theorem normal_separates {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (hne : i ≠ j) :
    dot (normal n i.val) (normal n j.val) < 1 := by
  obtain ⟨hh,_,ht⟩ := step_bounds n hn
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have ix : 0 ≤ (i.val:ℝ) := by positivity
  have jx : 0 ≤ (j.val:ℝ) := by positivity
  have hij : i.val ≠ j.val := fun e => hne (Fin.ext e)
  simp only [normal,dot_ray,add_sub_add_right_eq_sub,start]
  rcases lt_or_gt_of_ne hij with h|h
  · rw [← Real.cos_neg]
    have h' : (i.val:ℝ) < j.val := by exact_mod_cast h
    apply cos_short <;> nlinarith [mul_pos (sub_pos.mpr h') hh,
      mul_pos (by linarith : (0:ℝ)<(n:ℝ)-j.val+i.val) hh]
  · have h' : (j.val:ℝ) < i.val := by exact_mod_cast h
    apply cos_short <;> nlinarith [mul_pos (sub_pos.mpr h') hh,
      mul_pos (by linarith : (0:ℝ)<(n:ℝ)-i.val+j.val) hh]

end Fan

namespace Fan

private def turn (t : ℝ) (x : Point) : Point :=
  (Real.cos t*x.1-Real.sin t*x.2,Real.sin t*x.1+Real.cos t*x.2)

private theorem turn_dist (s : ℝ) (x y : Point) :
    squaredDistance (turn s x) (turn s y) = squaredDistance x y := by
  have c := Real.sin_sq_add_cos_sq s
  unfold squaredDistance turn
  dsimp
  linear_combination ((x.1-y.1)^2+(x.2-y.2)^2)*c

private theorem turn_zero (s : ℝ) : turn s 0 = 0 := by simp [turn]
private theorem turn_ray (t a : ℝ) : turn t (ray a) = ray (t+a) := by
  ext <;> simp [turn, ray, Real.cos_add, Real.sin_add]
private theorem turn_mid (t : ℝ) (a b : Point) : turn t (mid a b) = mid (turn t a) (turn t b) := by
  ext <;> dsimp [turn, mid] <;> ring

private theorem rotated_edges (n : ℕ) (i : Fin n) :
    turn (start n i.val) (1,0) = vertex n i.val ∧
    turn (start n i.val) (ray (2*Real.pi/(n:ℝ))) = vertex n (i.val+1) := by
  constructor
  · ext <;> simp [turn,vertex,ray]
  · rw [turn_ray,vertex,start_succ]
    congr 1
    unfold halfStep
    ring

theorem fan_congruent (n : ℕ) (i : Fin n) :
    (sectorTile n i).congruent (sectorPrototype n) := by
  obtain ⟨ha,hb⟩ := rotated_edges n i
  change squaredDistance (vertex n i.val) (vertex n (i.val+1)) = _ ∧
    squaredDistance (vertex n (i.val+1)) 0 = _ ∧ squaredDistance 0 (vertex n i.val) = _
  rw [← ha, ← hb]
  exact ⟨turn_dist _ _ _, by
    simpa [turn_zero, sectorPrototype, ray, squaredDistance] using
      turn_dist (start n i.val) (ray (2*Real.pi/(n:ℝ))) 0, by
    simpa [turn_zero, sectorPrototype, squaredDistance] using turn_dist (start n i.val) 0 (1,0)⟩

private def half (n : ℕ) (i : Fin n) (right : Bool) : Triangle :=
  let A := vertex n i.val
  let B := vertex n (i.val+1)
  triangle (if right then B else A) (mid A B)

private theorem half_congruent (n : ℕ) (i : Fin n) (b : Bool) :
    (half n i b).congruent (halfSectorPrototype n) := by
  let t := start n i.val
  let A : Point := (1,0)
  let B := ray (2*Real.pi/(n:ℝ))
  obtain ⟨ha,hb⟩ := rotated_edges n i
  have m : mid (vertex n i.val) (vertex n (i.val+1)) = turn t (mid A B) := by
    rw [turn_mid]; exact congrArg₂ mid ha.symm hb.symm
  have base : halfSectorPrototype n = triangle A (mid A B) := by
    dsimp [halfSectorPrototype,triangle,mid,A,B,ray]
    simp
  have radial : squaredDistance 0 B = squaredDistance 0 A := by
    dsimp [squaredDistance,A,B,ray]
    nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi/(n:ℝ))]
  have bisect : squaredDistance B (mid A B) = squaredDistance A (mid A B) := by
    dsimp [squaredDistance,mid]; ring
  have zm : squaredDistance (turn t (mid A B)) 0 = squaredDistance (mid A B) 0 := by
    simpa only [turn_zero] using turn_dist t (mid A B) 0
  have zA : squaredDistance 0 (turn t A) = squaredDistance 0 A := by
    simpa only [turn_zero] using turn_dist t 0 A
  have zB : squaredDistance 0 (turn t B) = squaredDistance 0 B := by
    simpa only [turn_zero] using turn_dist t 0 B
  cases b <;> rw [base] <;> simp only [half,triangle,Triangle.congruent,ite_true,ite_false,Bool.false_eq_true]
  · rw [m,← ha]
    exact ⟨turn_dist _ _ _, zm,zA⟩
  · rw [m,← hb]
    exact ⟨(turn_dist _ _ _).trans bisect,zm,zB.trans radial⟩

private theorem sector_subset {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (sectorTile n i).region ⊆ polygon n := by
  apply convexHull_min
  · intro x hx
    simp only [sectorTile,triangle,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact centre_mem n hn
    · exact vertex_mem hn (by omega)
    · exact vertex_mem hn (by omega)
  · rw [polygon_eq]; exact convex_convexHull _ _

end Fan

/-- The n centre sectors have equal sides, disjoint interiors and union the regular n-gon. -/
theorem sectorFan_tiles (n : ℕ) (hn : 3 ≤ n) :
    (∀ i : Fin n, (sectorTile n i).congruent (sectorPrototype n)) ∧
    (∀ i j : Fin n, i ≠ j → Disjoint (interior (sectorTile n i).region) (interior (sectorTile n j).region)) ∧
    (⋃ i : Fin n, (sectorTile n i).region) = polygon n := by
  refine ⟨fan_congruent n,?_,?_⟩
  · intro i j hij
    let f := dot (normal n j.val) - dot (normal n i.val)
    have hv : 0 < f (normal n j.val) := by
      change 0 < dot (normal n j.val) (normal n j.val) - dot (normal n i.val) (normal n j.val)
      have e : dot (normal n j.val) (normal n j.val) = 1 := by simp [normal]
      rw [e]; exact sub_pos.mpr (normal_separates hn i j hij)
    exact separate f _ _ _ hv (fun x hx => sub_nonpos.mpr (sector_wins hn i j x hx))
      (fun x hx => sub_nonneg.mpr (sector_wins hn j i x hx))
  · ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ => sector_subset hn i h, maximizing_sector hn⟩

/-- The centre construction gives n congruent pieces and the midpoint subdivision
gives 2n. Both constructions work for all n ≥ 3. -/
theorem sectorTileCounts (n : ℕ) (hn : 3 ≤ n) :
    TilesWithCount n n (sectorPrototype n) ∧ TilesWithCount n (2*n) (halfSectorPrototype n) := by
  obtain ⟨cong,sep,cover⟩ := sectorFan_tiles n hn
  refine ⟨⟨sectorTile n,cong,sep,cover⟩,?_⟩
  classical
  let e := Fintype.equivFin (Fin n × Bool)
  let pieces := fun i : Fin (Fintype.card (Fin n × Bool)) =>
    half n (e.symm i).1 (e.symm i).2
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hcard : Fintype.card (Fin n × Bool) = 2*n := by simp [Nat.mul_comm]
  rw [← hcard]
  refine ⟨pieces, fun i => half_congruent _ _ _, ?_, ?_⟩
  · intro i j hij
    obtain ⟨⟨u,k⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨v,l⟩,rfl⟩ := e.surjective j
    have ne : (u,k) ≠ (v,l) := fun eq => hij (congrArg e eq)
    simp only [pieces,Equiv.symm_apply_apply]
    have inside (t : Fin n) (c : Bool) : (half n t c).region ⊆ (sectorTile n t).region := by
      intro x hx
      apply (mid_split _ _ x).2
      cases c with
      | false => exact Or.inl hx
      | true => exact Or.inr hx
    by_cases he : u = v
    · subst v
      have hdet : 0 < det (vertex n u.val) (vertex n (u.val+1)) := by
        simp only [vertex,det_ray,start_succ,add_sub_cancel_left]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(step_bounds n hn).1]) (step_bounds n hn).2.1
      cases k <;> cases l
      · exact False.elim (ne rfl)
      · exact mid_disjoint _ _ hdet
      · exact (mid_disjoint _ _ hdet).symm
      · exact False.elim (ne rfl)
    · exact (sep u v he).mono (interior_mono (inside u k)) (interior_mono (inside v l))
  · ext x
    rw [← cover]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      -- Reindex the witness by the finite product equivalence.
      refine ⟨(e.symm i).1,?_⟩
      apply (mid_split _ _ x).2
      cases hb : (e.symm i).2
      · left; simpa [pieces,half,hb] using hi
      · right; simpa [pieces,half,hb] using hi
    · rintro ⟨i,hi⟩
      rcases (mid_split _ _ x).1 hi with hl|hr
      · exact ⟨e (i,false),by simpa [pieces,half] using hl⟩
      · exact ⟨e (i,true),by simpa [pieces,half] using hr⟩

theorem sectorAndHalfTile (n : ℕ) (hn : 3 ≤ n) :
    Tiles n (sectorPrototype n) ∧ Tiles n (halfSectorPrototype n) := by
  obtain ⟨a,b⟩ := sectorTileCounts n hn
  exact ⟨⟨n,by omega,a⟩,⟨2*n,by omega,b⟩⟩

end RegularPolygonTiling
