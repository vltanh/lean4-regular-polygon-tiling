module

public import RegularPolygonTiling.LocalAngles

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.LocalAngles
open Fan Set

theorem ray_mid_chord (a h : ℝ) : ray (a+h)-ray (a-h) =
    (2*Real.sin h) • ray (a+Real.pi/2) := by
  apply Prod.ext
  · dsimp [ray]
    rw [Real.cos_add_pi_div_two,Real.cos_add,Real.cos_sub]
    ring
  · dsimp [ray]
    rw [Real.sin_add_pi_div_two,Real.sin_add,Real.sin_sub]
    ring

private theorem ray_half_turn (a : ℝ) : ray (a+Real.pi) = -ray a := by
  apply Prod.ext <;> simp [ray,Real.cos_add_pi,Real.sin_add_pi]

/-- The incident angular measure at every original n-gon corner is
π−2π/n. Both adjacent supporting lines enter the proof. -/
theorem polygon_corner (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    angularMeasure (polygon n) (vertex n i.val) =
      ENNReal.ofReal (Real.pi*(1-2/(n : ℝ))) := by
  let a := start n i.val
  let h := halfStep n
  let x := vertex n i.val
  let l := a+h+Real.pi/2
  let u := (a-h+Real.pi/2)+Real.pi
  let q := (l+u)/2
  obtain ⟨hp,step,turn⟩ := step_bounds n hn
  have hq : l < q ∧ q < u := by
    dsimp [l,q,u,h]; constructor <;> linarith
  have span : u-l < Real.pi := by dsimp [u,l,h]; linarith
  have pos : 0 < 2*Real.sin h :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hp (by dsimp [h]; linarith))
  have prev : ∃ j : Fin n, vertex n j.val = ray (a-2*h) ∧ normal n j.val = ray (a-h) := by
    by_cases zero : i.val=0
    · let j : Fin n := ⟨n-1,by omega⟩
      have ja : start n j.val = 2*Real.pi - 2*h := by
        dsimp [j,start]; rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
        dsimp [h]; linarith [show ((n:ℝ)-1)*(2*halfStep n) = n*(2*halfStep n)-2*halfStep n by ring]
      have az : a=0 := by simp [a,start,zero]
      refine ⟨j,?_,?_⟩
      · unfold vertex
        rw [ja,az,zero_sub,← ray_period (-(2*h))]
        congr 1 <;> ring
      · unfold normal
        rw [ja,az,zero_sub,← ray_period (-h)]
        congr 1 <;> dsimp [h] <;> ring
    · let j : Fin n := ⟨i.val-1,by omega⟩
      have ja : start n j.val = a-2*h := by
        dsimp [j,a,h,start]
        rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
        ring
      refine ⟨j,?_,?_⟩
      · exact congrArg ray ja
      · unfold normal
        rw [ja]; congr 1 <;> dsimp [h] <;> ring
  obtain ⟨j,jv,jn⟩ := prev
  have cv : Convex ℝ (polygon n) := convex_convexHull _ _
  have cl : IsClosed (polygon n) := by rw [polygon_eq]; exact (finite_range _).isClosed_convexHull ℝ
  have forward := polygonSide_exposed n hn i
  have vx : x ∈ polygon n := by
    have hh := left_mem_segment ℝ (vertex n i.val) (vertex n (i.val+1))
    rw [← forward.2.2] at hh; exact hh.1
  have vy : vertex n (i.val+1) ∈ polygon n := by
    have hh := right_mem_segment ℝ (vertex n i.val) (vertex n (i.val+1))
    rw [← forward.2.2] at hh; exact hh.1
  have vz : vertex n j.val ∈ polygon n := by rw [polygon_eq]; exact subset_convexHull _ _ ⟨j,rfl⟩
  have va : vertex n (i.val+1)-x = (2*Real.sin h) • ray l := by
    have eq := ray_mid_chord (a+h) h
    simpa only [l,x,show (a+h)-h=a by ring,show (a+h)+h = a+2*h by ring,
      vertex,start_succ] using eq
  have vb : vertex n j.val-x = (2*Real.sin h) • ray u := by
    have eq := ray_mid_chord (a-h) h
    change vertex n j.val-ray a = _
    rw [jv,show u=(a-h+Real.pi/2)+Real.pi from rfl,ray_half_turn,smul_neg,← eq,neg_sub]
    rw [sub_add_cancel,show a-h-h=a-2*h by ring]
  have low : (l : Direction) ∈ directions (polygon n) x :=
    ⟨vx,_,pos,by change x+_ • ray l ∈ _; rw [← va]; simpa using vy⟩
  have high : (u : Direction) ∈ directions (polygon n) x :=
    ⟨vx,_,pos,by change x+_ • ray u ∈ _; rw [← vb]; simpa using vz⟩
  have supp (v : Point) (hv : v∈polygon n) :
      0 ≤ det (ray l) (v-x) ∧ 0 ≤ det (v-x) (ray u) := by
    have h₁ := support_poly hn i hv
    have h₂ := support_poly hn j hv
    have fx := (edge_projections n i.val).1
    have gx : dot (normal n j.val) x = Real.cos h := by
      rw [jn]; change dot (ray (a-h)) (ray a) = _
      rw [dot_ray,show (a-h)-a = -h by ring,Real.cos_neg]
    have left : det (ray l) (v-x) = -(dot (normal n i.val) (v-x)) := by
      dsimp [l,normal,a,h,det,dot,ray]; rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]; ring
    have right : det (v-x) (ray u) = -(dot (normal n j.val) (v-x)) := by
      rw [jn]; dsimp only [u]; rw [ray_half_turn]
      dsimp [det,dot,ray]; rw [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]; ring
    rw [left,right,map_sub,map_sub,show dot (normal n i.val) x = _ from fx,gx]
    dsimp only [h]; constructor <;> linarith
  have eq := angularMeasure_wedge _ cl cv _ l q u hq.1 hq.2 span.le low
    (between_rays _ cv x l q u hq.1 hq.2 span low high) high supp
  rw [eq]
  congr 1
  dsimp [u,l,h,halfStep]
  ring

end RegularPolygonTiling.LocalAngles
