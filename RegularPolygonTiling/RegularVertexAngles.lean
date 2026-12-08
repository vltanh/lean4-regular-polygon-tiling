module

public import RegularPolygonTiling.IncidenceRank

@[expose] public section
noncomputable section
namespace RegularPolygonTiling

/-- If all labels of one type at a corner occur at least twice, an oppositely
unbalanced row exists. It either gives the complementary corner angle or
forces the exceptional hexagon. -/
private theorem small_corner_count {ι : Type*} (V : Finset ι) (corners : Finset ι)
    (F G : ι → ℕ) (x y δ : ℝ) (xp : 0 < x) (yp : 0 < y) (xy : x+y=1)
    (δp : 0 < δ) (δl : δ < 1) (ex : δ≠2/3)
    (balance : ∑ j∈V,F j = ∑ j∈V,G j)
    (atcorner : ∀ j∈corners, (F j:ℝ)*x+(G j:ℝ)*y=δ)
    (other : ∀ j∈V, j∉corners → ∃ b : ℕ, b ≤ 2 ∧ (F j:ℝ)*x+(G j:ℝ)*y=b)
    (i : ι) (hi : i∈V) (ci : i∈corners) (f0 : F i=0) :
    x=δ ∨ y=δ := by
  classical
  have ei := atcorner i ci
  rw [f0,Nat.cast_zero,zero_mul,zero_add] at ei
  have gi : 0 < G i := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at ei; linarith
  by_cases one : G i=1
  · right; simpa [one] using ei
  have g2 : (2:ℝ) ≤ G i := by exact_mod_cast (show 2 ≤ G i by omega)
  have half : 1/2 < x := by linarith [mul_le_mul_of_nonneg_right g2 yp.le]
  have xmax : x < 1 := by linarith
  have w : ∃ j∈V, G j < F j := by
    by_contra! neg
    have lt : (∑ j∈V,F j)<∑ j∈V,G j :=
      Finset.sum_lt_sum neg ⟨i,hi,by omega⟩
    omega
  obtain ⟨j,hj,hgf⟩ := w
  have fpos : (1:ℝ) ≤ F j := by exact_mod_cast (show 1 ≤ F j by omega)
  by_cases cj : j∈corners
  · have e := atcorner j cj
    have gz : G j=0 := by
      by_contra nz
      have gp : (1:ℝ) ≤ G j := by exact_mod_cast (show 1 ≤ G j by omega)
      linarith [mul_le_mul_of_nonneg_right gp yp.le,mul_le_mul_of_nonneg_right fpos xp.le]
    rw [gz,Nat.cast_zero,zero_mul,add_zero] at e
    have fo : F j=1 := by
      by_contra nz
      have ge : (2:ℝ) ≤ F j := by exact_mod_cast (show 2 ≤ F j by omega)
      linarith [mul_le_mul_of_nonneg_right ge xp.le]
    exact Or.inl (by simpa [fo] using e)
  · obtain ⟨b,ble,eq⟩ := other j hj cj
    let m := F j-G j
    have mp : 0 < m := by dsimp [m]; omega
    have mr : (m:ℝ)=(F j:ℝ)-G j := Nat.cast_sub hgf.le
    have e : (m:ℝ)*x=(b:ℝ)-G j := by rw [mr]; linear_combination eq - (G j:ℝ)*xy
    have bound : (b:ℝ) ≤ 2 := by exact_mod_cast ble
    have gn : (0:ℝ) ≤ G j := Nat.cast_nonneg _
    have mlt : m ≤ 3 := by
      by_contra! large
      have ge : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
      linarith [mul_le_mul_of_nonneg_right ge xp.le]
    have low : (0:ℝ) < (b:ℝ)-G j := by rw [← e]; exact mul_pos (by exact_mod_cast mp) xp
    have gb : G j < b := by exact_mod_cast (sub_pos.mp low)
    let t := b-G j
    have tr : (t:ℝ)=(b:ℝ)-G j := Nat.cast_sub gb.le
    have tvals : t=1 ∨ t=2 := by dsimp only [t]; omega
    have mvals : m=1 ∨ m=2 ∨ m=3 := by omega
    rw [← tr] at e
    have eq23 : x=2/3 := by
      rcases mvals with h|h|h <;> rcases tvals with k|k <;>
        rw [h,k] at e <;> norm_num at e <;> linarith
    have ythird : y=1/3 := by linarith
    rw [ythird] at ei
    have g3 : (G i:ℝ) < 3 := by linarith
    have g₂ : G i=2 := by
      have : G i < 3 := by exact_mod_cast g3
      omega
    rw [g₂] at ei; norm_num at ei
    exact (ex (by linarith)).elim

/-- At allowed orders, equality of the first two label counts at every vertex
forces the third angle to be the normalized polygon angle or its supplement. -/
theorem unpaired_vertex_angle {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) :
    d.prototype.C=2/(n:ℝ) ∨ d.prototype.C=1-2/(n:ℝ) := by
  classical
  let V := tilingVertices n d.pieces
  let M := polygonCorners n
  let F (j : Point) := (vertexCounts d.pieces j).p
  let G (j : Point) := (vertexCounts d.pieces j).r
  let x := d.prototype.A+d.prototype.B
  let y := d.prototype.C
  let δ := 1-2/(n:ℝ)
  have rot (s : Triangle) (h : s.nondegenerate) : (Triangle.mk s.q s.r s.p).nondegenerate := by
    apply sub_ne_zero.mp
    have e : (Triangle.mk s.q s.r s.p).cross=s.cross := by unfold Triangle.cross; ring
    change (Triangle.mk s.q s.r s.p).cross≠0
    rw [e]; exact sub_ne_zero.mpr h
  let t := Triangle.mk d.prototype.q d.prototype.r d.prototype.p
  let u := Triangle.mk t.q t.r t.p
  have nt : t.nondegenerate := rot d.prototype d.nd
  have xp : 0 < x := add_pos (angle_pos d.prototype d.nd) (angle_pos t nt)
  have yp : 0 < y := angle_pos u (rot t nt)
  have sum : x+y=1 := triangle_angle_sum _ d.nd
  have enough : (2:ℝ) < n := by exact_mod_cast (show 2 < n by have := hn.1; omega)
  have np : (0:ℝ) < n := by linarith
  have δp : 0 < δ := sub_pos.mpr ((div_lt_one np).mpr enough)
  have δl : δ < 1 := by dsimp [δ]; linarith [div_pos two_pos np]
  have ex : δ≠2/3 := by
    intro eq
    dsimp only [δ] at eq
    field_simp [np.ne'] at eq
    exact hn.2.2.2 (by exact_mod_cast (show (n:ℝ)=6 by linarith))
  obtain ⟨p,_,r⟩ := total_vertex_counts n d.pieces
  have bal : ∑ j∈V,F j = ∑ j∈V,G j := p.trans r.symm
  obtain ⟨c,o⟩ := real_vertex_sums d hn.1
  have mem (j : Point) (h : j∈M) : j∈V := Finset.mem_union_left _ h
  have eval (j : Point) (h : j∈V) : (vertexCounts d.pieces j).realWeight d.prototype =
      (F j:ℝ)*x+(G j:ℝ)*y := by
    dsimp only [Counts.realWeight,x,y,F,G]; rw [← paired j h]; ring
  have corners (j : Point) (h : j∈M) : (F j:ℝ)*x+(G j:ℝ)*y=δ :=
    (eval j (mem j h)).symm.trans (c j h)
  have others (j : Point) (h : j∈V) (c : j∉M) :
      ∃ b : ℕ, b ≤ 2 ∧ (F j:ℝ)*x+(G j:ℝ)*y=b := by
    rw [← eval j h]; exact o j h c
  let i := Fan.vertex n 0
  have ci : i∈M := Finset.mem_image.mpr ⟨⟨0,by have := hn.1; omega⟩,Finset.mem_univ _,rfl⟩
  have eq := corners i ci
  have result : x=δ ∨ y=δ := by
    by_cases f : F i=0
    · exact small_corner_count V M F G x y δ xp yp sum δp δl ex bal corners others i (mem i ci) ci f
    · have fpos : (1:ℝ) ≤ F i := by exact_mod_cast (show 1 ≤ F i by omega)
      have g : G i=0 := by
        by_contra g
        have gpos : (1:ℝ) ≤ G i := by exact_mod_cast (show 1 ≤ G i by omega)
        linarith [mul_le_mul_of_nonneg_right fpos xp.le,mul_le_mul_of_nonneg_right gpos yp.le]
      exact (small_corner_count V M G F y x δ yp xp (by linarith) δp δl ex bal.symm
        (fun j hj => by simpa only [add_comm] using corners j hj)
        (fun j hj nc => by simpa only [add_comm] using others j hj nc) i (mem i ci) ci g).symm
  rcases result with eq|eq
  · left; change y=2/(n:ℝ); dsimp only [δ] at eq; linarith
  · exact Or.inr eq

end RegularPolygonTiling
