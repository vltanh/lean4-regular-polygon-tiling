module

public import RegularPolygonTiling.SectorFan
public import RegularPolygonTiling.SupportingEdges

@[expose] public section

noncomputable section

namespace RegularPolygonTiling
open Fan

private theorem first_side_strict {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : 2 ≤ j.val) :
    dot (normal n 0) (vertex n j.val) < Real.cos (halfStep n) := by
  obtain ⟨hh,hu,ht⟩ := step_bounds n hn
  let h := halfStep n
  let t := (j.val:ℝ)*(2*h)-h
  have hj' : (2:ℝ) ≤ j.val := by exact_mod_cast hj
  have hjn : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  have lo : h < t := by
    dsimp only [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ h from hh.le)]
  have hi : t < 2*Real.pi-h := by
    dsimp only [t]
    nlinarith [mul_pos (sub_pos.mpr hjn) (show 0 < h from hh),show (n:ℝ)*(2*h) = 2*Real.pi from ht]
  have expr : dot (normal n 0) (vertex n j.val) = Real.cos t := by
    simp only [normal,vertex,dot_ray,start,Nat.cast_zero,zero_mul,zero_add]
    rw [← Real.cos_neg t]
    congr 1
    dsimp [t, h]
    ring
  rw [expr]
  by_cases hu' : t ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hh.le hu' lo
  · rw [← Real.cos_two_pi_sub t]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi hh.le <;> linarith

/-- The first two vertices are distinct, and their squared distance is the squared
chord length of the unit circle at the exterior angle 2π/n. -/
theorem firstSide_chord (n : ℕ) (hn : 3 ≤ n) :
    vertex n 0 ≠ vertex n 1 ∧
    squaredDistance (vertex n 0) (vertex n 1) = 2*(1-Real.cos (2*Real.pi/(n:ℝ))) := by
  obtain ⟨hh,hu,_⟩ := step_bounds n hn
  have angle : start n 1 = 2*Real.pi/(n:ℝ) := by unfold start halfStep; push_cast; ring
  have hz : start n 0 = 0 := by simp [start]
  have hsin : 0 < Real.sin (start n 1) := by
    have h1 : start n 1 = 2*halfStep n := by simp [start]
    rw [h1]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hu
  constructor
  · intro e
    have eqn := congrArg Prod.snd e
    change Real.sin (start n 0) = Real.sin (start n 1) at eqn
    rw [hz,Real.sin_zero] at eqn
    linarith
  · simp [squaredDistance,vertex,ray,hz,angle]
    nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi/(n:ℝ))]

/-- Maximizing the first midpoint normal exposes exactly the first closed side
of the convex hull, including its two endpoints. -/
theorem firstSide_exposed (n : ℕ) (hn : 3 ≤ n) :
    dot (normal n 0) ≠ 0 ∧
    (∀ p ∈ polygon n, dot (normal n 0) p ≤ Real.cos (halfStep n)) ∧
    polygon n ∩ {p | dot (normal n 0) p = Real.cos (halfStep n)} =
      segment ℝ (vertex n 0) (vertex n 1) := by
  let f := dot (normal n 0)
  let c := Real.cos (halfStep n)
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  have h0 : f (vertex n 0) = c := (edge_projections n 0).1
  have h1 : f (vertex n 1) = c := (edge_projections n 0).2
  have hpos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(step_bounds n hn).1,Real.pi_pos],by linarith [(step_bounds n hn).2.1]⟩
  refine ⟨?_,fun _ hp => support_poly hn i₀ hp,?_⟩
  · change f ≠ 0
    intro e
    rw [e] at h0
    change 0 = c at h0
    linarith
  · rw [polygon_eq, hull_support_line _ f c (by rintro p ⟨j,rfl⟩; exact chord_support hn i₀ j)]
    have ends : Set.range (fun i : Fin n => vertex n i.val) ∩ {p | f p = c} =
        {vertex n 0,vertex n 1} := by
      ext p
      constructor
      · rintro ⟨⟨j,rfl⟩,he⟩
        by_cases hj : j.val=0
        · simp [hj]
        by_cases hk : j.val=1
        · simp [hk]
        exact False.elim ((first_side_strict hn j (by omega)).ne he)
      · intro hp
        rcases (Set.mem_insert_iff.mp hp) with h|h
        · subst p; exact ⟨⟨i₀,rfl⟩,h0⟩
        · have hp' : p = vertex n 1 := Set.mem_singleton_iff.mp h
          subst p; exact ⟨⟨i₁,rfl⟩,h1⟩
    change convexHull ℝ (Set.range (fun i : Fin n => vertex n i.val) ∩ {p | f p = c}) = _
    rw [ends,convexHull_pair]

private theorem strict_between {h t : ℝ} (h₀ : 0 ≤ h) (lo : h < t) (hi : t < 2*Real.pi-h) :
    Real.cos t < Real.cos h := by
  by_cases hc : t ≤ Real.pi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi h₀ hc lo
  · rw [← Real.cos_two_pi_sub t]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi h₀ <;> linarith

private theorem side_support_strict {n : ℕ} (hn : 3 ≤ n) (i j : Fin n)
    (h₁ : j.val ≠ i.val) (h₂ : j.val ≠ i.val+1) (hw : ¬ (i.val+1=n ∧ j.val=0)) :
    dot (normal n i.val) (vertex n j.val) < Real.cos (halfStep n) := by
  obtain ⟨hh,_,ht⟩ := step_bounds n hn
  have ij := i.isLt
  have jj := j.isLt
  simp only [normal,vertex,dot_ray,start]
  rcases lt_or_gt_of_ne h₁ with lo|hi
  · have a : (j.val : ℝ) < i.val := by exact_mod_cast lo
    have b : (i.val : ℝ)+1 < (n:ℝ)+j.val := by exact_mod_cast (show i.val+1 < n+j.val by omega)
    apply strict_between hh.le
    · nlinarith [mul_pos (sub_pos.mpr a) hh]
    · nlinarith [mul_pos (sub_pos.mpr b) hh]
  · have a : (i.val : ℝ)+1 < j.val := by exact_mod_cast (show i.val+1 < j.val by omega)
    have b : (j.val : ℝ) < (n:ℝ)+i.val := by exact_mod_cast (show j.val < n+i.val by omega)
    rw [← Real.cos_neg]
    apply strict_between hh.le
    · nlinarith [mul_pos (sub_pos.mpr a) hh]
    · nlinarith [mul_pos (sub_pos.mpr b) hh]

theorem vertex_wrap {n : ℕ} (hn : 3 ≤ n) : vertex n n = vertex n 0 := by
  have h := (step_bounds n hn).2.2
  simp [vertex,start,h,ray]

/-- At every polygon edge, only its two endpoints maximize the corresponding
outward normal, including across the wrap from the last vertex to the first. -/
theorem polygonSide_exposed (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    dot (normal n i.val) ≠ 0 ∧
    (∀ p ∈ polygon n, dot (normal n i.val) p ≤ Real.cos (halfStep n)) ∧
    polygon n ∩ {p | dot (normal n i.val) p = Real.cos (halfStep n)} =
      segment ℝ (vertex n i.val) (vertex n (i.val+1)) := by
  let f := dot (normal n i.val)
  let c := Real.cos (halfStep n)
  obtain ⟨h0,h1⟩ := edge_projections n i.val
  have hpos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(step_bounds n hn).1,Real.pi_pos],by linarith [(step_bounds n hn).2.1]⟩
  have right : vertex n (i.val+1) ∈ Set.range (fun j : Fin n => vertex n j.val) := by
    by_cases h : i.val+1 < n
    · exact ⟨⟨i.val+1,h⟩,rfl⟩
    · have e : i.val+1 = n := by omega
      exact ⟨⟨0,by omega⟩,by rw [e,vertex_wrap hn]⟩
  refine ⟨?_,fun _ hp => support_poly hn i hp,?_⟩
  · intro e
    rw [e] at h0
    change 0 = c at h0
    linarith
  · rw [polygon_eq,hull_support_line _ f c (by rintro x ⟨j,rfl⟩; exact chord_support hn i j)]
    have ends : Set.range (fun j : Fin n => vertex n j.val) ∩ {p | f p = c} =
        {vertex n i.val,vertex n (i.val+1)} := by
      ext x
      constructor
      · rintro ⟨⟨j,rfl⟩,hj⟩
        by_cases a : j.val = i.val
        · simp [a]
        by_cases b : j.val = i.val+1
        · simp [b]
        by_cases w : i.val+1=n ∧ j.val=0
        · simp [w.1,w.2,vertex_wrap hn]
        exact False.elim ((side_support_strict hn i j a b w).ne hj)
      · intro hx
        rcases Set.mem_insert_iff.mp hx with e|e
        · subst x; exact ⟨⟨i,rfl⟩,h0⟩
        · have he := Set.mem_singleton_iff.mp e
          subst x; exact ⟨right,h1⟩
    change convexHull ℝ (Set.range (fun j : Fin n => vertex n j.val) ∩ {p | f p = c}) = _
    rw [ends,convexHull_pair]

/-- Polygon sides containing a given point, including at their endpoints. -/
def incidentPolygonSides (n : ℕ) (x : Point) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n => x∈segment ℝ (vertex n i.val) (vertex n (i.val+1))

/-- A point of the plane belongs to at most two closed polygon sides.
Every supporting line through the point also contains a fixed endpoint
of one side through it, chosen with positive barycentric coefficient. -/
theorem polygonSide_multiplicity (n : ℕ) (hn : 3≤n) (x : Point) :
    (incidentPolygonSides n x).card≤2 := by
  classical
  let S := Finset.univ.filter fun i : Fin n => x∈segment ℝ (vertex n i.val) (vertex n (i.val+1))
  change S.card≤2
  rcases S.eq_empty_or_nonempty with empty|⟨i,hi⟩
  · simp [empty]
  have hx := (Finset.mem_filter.mp hi).2
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u,hu,ex⟩ := hx
  let r : Fin n := if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
  have vr : vertex n r.val=vertex n (i.val+1) := by
    dsimp [r]; split_ifs with h
    · rfl
    · rw [show i.val+1=n by omega,vertex_wrap hn]
  let k : Fin n := if u<1 then i else r
  let prev : Fin n := ⟨if k.val=0 then n-1 else k.val-1,by split_ifs <;> omega⟩
  have sub : S ⊆ {k,prev} := by
    intro j hj
    let f := dot (normal n j.val)
    let c := Real.cos (halfStep n)
    have on := (Finset.mem_filter.mp hj).2
    rw [← (polygonSide_exposed n hn j).2.2] at on
    have fj : f x=c := on.2
    have va : f (vertex n i.val)≤c := chord_support hn j i
    have vb : f (vertex n (i.val+1))≤c := vr ▸ chord_support hn j r
    rw [← ex,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at fj
    have hit : f (vertex n k.val)=c := by
      by_cases hu1 : u<1
      · simp only [k,if_pos hu1]
        apply le_antisymm va
        by_contra! strict
        nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr strict),
          mul_nonneg hu.1 (sub_nonneg.mpr vb)]
      · have he : u=1 := le_antisymm hu.2 (le_of_not_gt hu1)
        simp only [k,if_neg hu1,vr]
        simpa only [he,sub_self,zero_mul,one_mul,zero_add] using fj
    by_cases eq : k.val=j.val
    · simp [show j=k from Fin.ext eq.symm]
    have out : k.val=j.val+1 ∨ (j.val+1=n ∧ k.val=0) := by
      by_contra no
      exact (side_support_strict hn j k eq (fun h => no (Or.inl h)) (fun h => no (Or.inr h))).ne hit
    have jp : j=prev := by
      apply Fin.ext
      dsimp only [prev]
      split_ifs <;> rcases out with h|h <;> omega
    simp [jp]
  calc
    S.card ≤ ({k,prev} : Finset (Fin n)).card := Finset.card_le_card sub
    _ ≤ 2 := by by_cases eq : k=prev <;> simp [eq]

/-- Every consecutive vertex pair has the same nonzero chord length. -/
theorem polygonSide_chord (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    vertex n i.val ≠ vertex n (i.val+1) ∧
    squaredDistance (vertex n i.val) (vertex n (i.val+1)) = 2*(1-Real.cos (2*Real.pi/(n:ℝ))) := by
  obtain ⟨hh,hu,_⟩ := step_bounds n hn
  let i₀ : Fin n := ⟨0,by omega⟩
  have one := (fan_congruent n i).1.trans (fan_congruent n i₀).1.symm
  refine ⟨?_,one.trans (firstSide_chord n hn).2⟩
  intro he
  have hd : 0 < det (vertex n i.val) (vertex n (i.val+1)) := by
    simp only [vertex,det_ray,start_succ,add_sub_cancel_left]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hu
  rw [he] at hd
  simp [det, mul_comm] at hd

/-- For an actual Euclidean tiling, summing the exposed tile sides on the
first polygon edge gives an integral chord equation in the three side types. -/
theorem firstSide_counts (k : Key) (hn : 3 ≤ k.sides) (t : Triangle) (ht : t.nondegenerate)
    (perm : t.angles.Perm k.angles) (tiling : Tiles k.sides t) :
    ∃ u v w : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 < u+v+w ∧
      (t.sineScale * ((u:ℝ)*Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ)) +
        (v:ℝ)*Real.sin (Real.pi*(k.b:ℝ)/(k.denominator:ℝ)) +
        (w:ℝ)*Real.sin (Real.pi*(k.c:ℝ)/(k.denominator:ℝ))))^2 =
        2*(1-Real.cos (2*Real.pi/(k.sides:ℝ))) := by
  let a := vertex k.sides 0
  let b := vertex k.sides 1
  obtain ⟨hab,hch⟩ := firstSide_chord k.sides hn
  obtain ⟨hf,hs,hface⟩ := firstSide_exposed k.sides hn
  obtain ⟨u,v,w,he⟩ := whole_side_counts k.sides t ht tiling a b hab _ hf _ hs hface
  have side_sq : (sideLength a b)^2 = squaredDistance a b := Real.sq_sqrt (by
    unfold squaredDistance; positivity)
  have hD : 0 < sideLength a b := by
    apply Real.sqrt_pos.mpr
    have hcoord : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra! eq
      exact hab (Prod.ext eq.1 eq.2)
    unfold squaredDistance
    rcases hcoord with neq|neq
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr neq),sq_nonneg (a.2-b.2)]
    · nlinarith [sq_nonneg (a.1-b.1),sq_pos_of_ne_zero (sub_ne_zero.mpr neq)]
  obtain ⟨i,j,k',hpos,edge⟩ := relabel_side_counts t k ht perm _ hD u v w he
  refine ⟨i,j,k',by positivity,by positivity,by positivity,by exact_mod_cast hpos,?_⟩
  push_cast
  rw [← edge,side_sq]
  exact hch

end RegularPolygonTiling
