module

public import RegularPolygonTiling.HalfCornerFamilies
public import RegularPolygonTiling.ThirdsHalf
public import RegularPolygonTiling.IntervalUnit

@[expose] public section
namespace RegularPolygonTiling.HalfCorner

private theorem clear_ratio (n D u f z : ℕ) (dp : 0 < D)
    (h : (f:ℚ)*n*((u:ℚ)/D)=z) : (f*n)*u=z*D := by
  have nz : (D:ℚ)≠0 := by exact_mod_cast dp.ne'
  have eq : (f:ℚ)*n*u=z*D := by
    calc
      _ = ((f:ℚ)*n*((u:ℚ)/D))*D := by field_simp
      _ = _ := by rw [h]
  exact_mod_cast eq

private theorem finish (k : Key) (d : LabelledDissection k) (hn : 421 ≤ k.sides)
    (key : CapFree.keydata k) (v w : ℕ) (vtag : v=k.b ∨ v=k.c)
    (perm : [k.a,v,w].Perm [k.a,k.b,k.c])
    (a c : ℚ) (av : a=(v:ℚ)/k.denominator) (cw : c=(w:ℚ)/k.denominator)
    (shape : k.rationals.Perm [a,k.qa,c]) (half : a=cornerAngle k.sides/2)
    (sum : a+k.qa+c=1) (sm : FiveSmall k.sides k.qa) : CanonicalQ k := by
  let n := k.sides
  let D := k.denominator
  have dp : 0 < D := by obtain ⟨_,_,_,_⟩ := key; dsimp [D]; omega
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  let h : ℚ := 1/2-1/n
  have ah : a=h := by rw [half,cornerAngle]; dsimp [h,n]; ring
  have scaled : (2*n)*v=D*(n-2) := by
    rw [Nat.mul_comm D]; apply clear_ratio _ _ _ _ _ dp
    change (2:ℚ)*n*((v:ℚ)/D)=(↑(n-2):ℚ)
    rw [← av,Nat.cast_sub (by dsimp [n]; omega : 2 ≤ n),Nat.cast_ofNat,ah]
    dsimp [h]; field_simp [np.ne'] <;> ring
  have ends (f : ℕ) (eq : (f:ℚ)*n*k.qa∈[(2:ℚ),4]) :
      f*n*k.a=2*D ∨ f*n*k.a=4*D := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
    rcases eq with z|z
    · exact Or.inl (clear_ratio n D k.a f 2 dp z)
    · exact Or.inr (clear_ratio n D k.a f 4 dp z)
  rcases sm with third|one|third|two|four
  · change 3*(n:ℚ)*k.qa=2 at third
    exact (CornerArithmetic.thirds_half_impossible k d hn key v vtag scaled
      (ends 3 (by change 3*(n:ℚ)*k.qa ∈ _; simp [third]))).elim
  · have b : k.qa=1/(n:ℚ) := (eq_div_iff np.ne').mpr (by linear_combination one)
    have y : c=1/2 := by rw [ah,b] at sum; dsimp only [h] at sum; linarith
    exact Or.inr (by simpa only [ah,b,y] using shape)
  · change 3*(n:ℚ)*k.qa=4 at third
    exact (CornerArithmetic.thirds_half_impossible k d hn key v vtag scaled
      (ends 3 (by change 3*(n:ℚ)*k.qa ∈ _; simp [third]))).elim
  · have b : k.qa=2/(n:ℚ) := (eq_div_iff np.ne').mpr (by linear_combination two)
    have y : c=h := by rw [ah,b] at sum; dsimp only [h] at sum ⊢; linear_combination sum
    exact Or.inl ((by simpa only [ah,b,y] using shape :
      k.rationals.Perm [h,2/(n:ℚ),h]).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  · have eq4 : n*k.a=4*D := by
      have eq : (1:ℚ)*n*((k.a:ℚ)/D)=4 := by
        rw [one_mul]
        change ((k.sides:ℚ)*k.qa)=4
        exact four
      simpa only [one_mul] using clear_ratio n D k.a 1 4 dp eq
    have total : k.a+v+w=D := by
      have eq := perm.sum_eq
      simp only [List.sum_cons,List.sum_nil,add_zero] at eq
      dsimp [D]
      have total := key.2.2.2
      omega
    have last : (2*n)*w=D*(n-6) := by
      have e := congrArg (fun z : ℕ => (2*n)*z) total
      have a₂ := congrArg (fun z : ℕ => D*z) (show n-2+2=n by dsimp [n]; omega)
      have a₆ := congrArg (fun z : ℕ => D*z) (show n-6+6=n by dsimp [n]; omega)
      nlinarith only [e,a₂,a₆,eq4,scaled]
    exact (CornerArithmetic.four_over_order_impossible k d (by omega) key k.a v w perm eq4 scaled last).elim

end HalfCorner

set_option maxHeartbeats 2000000 in
/-- The half-corner alternative of the large-order angle theorem follows
uniformly at every order above 420. It does not require an original-corner
multiplicity bound or a conjugated corner equation. -/
theorem large_half_corner_canonical (k : Key) (d : LabelledDissection k) (hn : 421 ≤ k.sides)
    (key : CapFree.keydata k) (irr : d.irregular)
    (half : k.qa=cornerAngle k.sides/2 ∨ k.qb=cornerAngle k.sides/2 ∨ k.qc=cornerAngle k.sides/2) :
    CanonicalQ k := by
  classical
  have allowed : AllowedOrder k.sides := by unfold AllowedOrder; omega
  let S := CapFree.asSystem k d allowed key irr
  let M := tilingVertices k.sides d.pieces
  let g := vertexCounts d.pieces
  have ap : 0 < k.qa := S.positive
  have ab : k.qa ≤ k.qb := S.ab
  have bc : k.qb ≤ k.qc := S.bc
  have sum : k.qa+k.qb+k.qc=1 := S.sum
  have weight (x : Point) (hx : x∈M) :
      (g x).p*k.qa+(g x).q*k.qb+(g x).r*k.qc∈[cornerAngle k.sides,1,2] := S.weight x hx
  obtain ⟨p,q,r⟩ := total_vertex_counts k.sides d.pieces
  have P : (∑ x∈M, ((g x).p:ℤ))=d.count := by exact_mod_cast p
  have Q : (∑ x∈M, ((g x).q:ℤ))=d.count := by exact_mod_cast q
  have R : (∑ x∈M, ((g x).r:ℤ))=d.count := by exact_mod_cast r
  let x := Fan.vertex k.sides 0
  have orig : x∈polygonCorners k.sides := Finset.mem_image_of_mem (fun i : Fin k.sides => Fan.vertex k.sides i.val)
    (Finset.mem_univ (⟨0,by omega⟩ : Fin k.sides))
  have vx : x∈M := Finset.mem_union_left _ orig
  have eq := (CapFree.expands k (g x)).trans ((labelled_vertex_weights k d allowed.1).1 x orig).2
  rcases half with first|second|third
  · have np : (0:ℚ) < k.sides := by exact_mod_cast (show 0 < k.sides by omega)
    have bound : 2/(k.sides:ℚ) < 1/3 := (div_lt_iff₀ np).2 (by
      have h : (421:ℚ) ≤ k.sides := by exact_mod_cast hn
      linarith)
    unfold cornerAngle at first
    linarith
  · let v (x : Point) : Counts := ⟨(g x).q,(g x).p,(g x).r⟩
    obtain ⟨i,hi,lt⟩ := HalfCorner.small_row M (fun y => (g y).p) (fun y => (g y).r)
      (p.trans r.symm) (by obtain ⟨z,hz,ne⟩ := irr.2.2; exact ⟨z,hz,ne.symm⟩)
    have five := HalfCorner.five_small k.sides hn M v k.qb k.qa k.qc second ap (ab.trans bc)
      (by linarith) (Q.trans R.symm) (P.trans R.symm)
      (fun y hy => by simpa only [v,add_comm,add_assoc,add_left_comm] using weight y hy)
      ⟨x,vx,by dsimp only [v]; linarith⟩ ⟨i,hi,lt⟩
    apply HalfCorner.finish k d hn key k.b k.c (Or.inl rfl) (List.Perm.refl _)
      k.qb k.qc rfl rfl _ second (by linarith) five
    exact List.Perm.swap _ _ _
  · let v (x : Point) : Counts := ⟨(g x).r,(g x).p,(g x).q⟩
    obtain ⟨i,hi,lt⟩ := HalfCorner.small_row M (fun y => (g y).p) (fun y => (g y).q)
      (p.trans q.symm) irr.1
    have five := HalfCorner.five_small k.sides hn M v k.qc k.qa k.qb third ap ab
      (by linarith) (R.trans Q.symm) (P.trans Q.symm)
      (fun y hy => by simpa only [v,add_comm,add_assoc,add_left_comm] using weight y hy)
      ⟨x,vx,by dsimp only [v]; linarith⟩ ⟨i,hi,lt⟩
    apply HalfCorner.finish k d hn key k.c k.b (Or.inr rfl)
      (List.Perm.cons _ (List.Perm.swap _ _ _)) k.qc k.qb rfl rfl _ third (by linarith) five
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)

end RegularPolygonTiling
