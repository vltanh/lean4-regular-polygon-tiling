module

public import RegularPolygonTiling.HalfCornerLaw
public import RegularPolygonTiling.UniformCornerCap

@[expose] public section
namespace RegularPolygonTiling

private theorem canonical_from_central (k : Key) (d : LabelledDissection k) (hn : 25 ≤ k.sides)
    (key : CapFree.keydata k) (u v w : ℕ) (perm : [u,v,w].Perm [k.a,k.b,k.c])
    (central : (u:ℚ)/k.denominator=2/(k.sides:ℚ)) : CanonicalQ k := by
  let f (t : ℕ) : ℚ := (t:ℚ)/k.denominator
  have dp : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
  have np : (0:ℚ) < k.sides := by exact_mod_cast (show 0 < k.sides by omega)
  have du : k.sides*u=k.denominator*2 := by
    have eq := (div_eq_div_iff (show (k.denominator:ℚ)≠0 by exact_mod_cast dp.ne') np.ne').mp central
    calc
      k.sides*u=u*k.sides := Nat.mul_comm _ _
      _ = 2*k.denominator := by exact_mod_cast eq
      _ = _ := Nat.mul_comm _ _
  have same := CornerArithmetic.central_angle_isosceles k d (by omega) key u v w perm du
  have p : [f u,f v,f w].Perm k.rationals := perm.map f
  have sum : f u+f v+f w=1 := by
    have funSum := p.sum_eq
    change [f u,f v,f w].sum = [k.qa,k.qb,k.qc].sum at funSum
    have sa : k.qa+k.qb+k.qc=1 := by
      unfold Key.qa Key.qb Key.qc
      have tot : (k.a:ℚ)+k.b+k.c=k.denominator := by exact_mod_cast key.2.2.2
      field_simp [show (k.denominator:ℚ)≠0 by exact_mod_cast dp.ne']; linarith
    simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using
      funSum.trans (by simpa only [List.sum_cons,List.sum_nil,add_zero,add_assoc] using sa)
  let h : ℚ := 1/2-1/(k.sides:ℚ)
  change f u=_ at central
  have fv : f v=h := by
    rw [← same,central] at sum
    dsimp only [h]; linear_combination sum/2
  have fw : f w=h := same ▸ fv
  have pc : k.rationals.Perm [2/(k.sides:ℚ),h,h] := by simpa only [central,fv,fw] using p.symm
  exact Or.inl (pc.trans ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))

/-- At a corner with at most two angles, the single-angle case gives an
impossible tip. Distinct angles give a canonical triangle. Equal angles
give a half-corner angle. -/
theorem canonical_or_half_of_one_corner (k : Key) (d : LabelledDissection k) (hn : 25 ≤ k.sides)
    (key : CapFree.keydata k) (irr : d.irregular)
    (corner : ∃ x∈polygonCorners k.sides, let v := vertexCounts d.pieces x; v.p+v.q+v.r ≤ 2) :
    CanonicalQ k ∨
      (k.qa=cornerAngle k.sides/2 ∨ k.qb=cornerAngle k.sides/2 ∨ k.qc=cornerAngle k.sides/2) := by
  obtain ⟨x,hx,cap⟩ := corner
  let n := k.sides
  let v := vertexCounts d.pieces x
  have allowed : AllowedOrder k.sides := by unfold AllowedOrder; omega
  let S := CapFree.asSystem k d allowed key irr
  have ap : 0 < k.qa := S.positive
  have ab : k.qa ≤ k.qb := S.ab
  have bc : k.qb ≤ k.qc := S.bc
  have sum : k.qa+k.qb+k.qc=1 := S.sum
  obtain ⟨pos,wt⟩ := (labelled_vertex_weights k d allowed.1).1 x hx
  have seed := corner_seed k.qa k.qb k.qc (cornerAngle n) v.p v.q v.r pos cap sum ((CapFree.expands k v).trans wt)
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have bound : 2/(n:ℚ) < 1/2 := (div_lt_iff₀ np).mpr (by
    have z : (25:ℚ) ≤ n := by exact_mod_cast hn
    linarith)
  have single (e : k.qc=cornerAngle n) : False := by
    have dp : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
    have e' : (k.c:ℚ)/k.denominator=((n-2:ℕ):ℚ)/n := by
      change k.qc=_; rw [e,cornerAngle,Nat.cast_sub (by dsimp [n]; omega : 2 ≤ n),Nat.cast_ofNat]
      field_simp [np.ne'] <;> ring
    have cross := (div_eq_div_iff (show (k.denominator:ℚ)≠0 by exact_mod_cast dp.ne') np.ne').mp e'
    have natCross : n*k.c=(n-2)*k.denominator := by rw [Nat.mul_comm n]; exact_mod_cast cross
    have eq := CornerArithmetic.single_corner_isosceles k d (by omega) key natCross
    have eq' : k.qa=k.qb := by unfold Key.qa Key.qb; rw [eq]
    have a : k.qa=1/(n:ℚ) := by rw [← eq',e,cornerAngle] at sum; linear_combination sum/2
    have tip : k.rationals.Perm [1/(n:ℚ),1/(n:ℚ),1-2/(n:ℚ)] := by
      change [k.qa,k.qb,k.qc].Perm _
      rw [← eq',a,e,cornerAngle] <;> exact List.Perm.refl _
    have pt : k.angles.Perm (tipAngles n) := by
      simpa [Key.angles,tipAngles] using tip.map (fun z : ℚ => (z:ℝ))
    exact tipShapeImpossible n allowed ⟨d.prototype,d.nd,by simpa only [d.angles] using pt,
      d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  rcases seed with (s|s|s)|(s|s|s)|(s|s|s)
  · unfold cornerAngle at s; linarith
  · exact Or.inr (Or.inl (by linarith))
  · left
    exact canonical_from_central k d hn key k.a k.b k.c (List.Perm.refl _) (by
      change k.qa=_; unfold cornerAngle at s; linarith)
  · unfold cornerAngle at s; linarith
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · left
    exact canonical_from_central k d hn key k.b k.a k.c (List.Perm.swap _ _ _) (by
      change k.qb=_; unfold cornerAngle at s; linarith)
  · exact (single s).elim
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · left
    exact canonical_from_central k d hn key k.c k.a k.b
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))) (by
      change k.qc=_; unfold cornerAngle at s; linarith)

/-- For large irregular congruent dissections, one original corner
occupied by at most two tile angles determines a canonical triangle. -/
theorem large_canonical_of_one_corner (k : Key) (d : LabelledDissection k) (hn : 421 ≤ k.sides)
    (key : CapFree.keydata k) (irr : d.irregular)
    (corner : ∃ x∈polygonCorners k.sides, let v := vertexCounts d.pieces x; v.p+v.q+v.r ≤ 2) :
    CanonicalQ k := by
  rcases canonical_or_half_of_one_corner k d (by omega) key irr corner with canon|half
  · exact canon
  · exact large_half_corner_canonical k d hn key irr half

/-- One polygon corner satisfying the conjugated angle identities suffices. -/
theorem large_canonical_of_one_galois_corner (k : Key) (d : LabelledDissection k)
    (hn : 421 ≤ k.sides) (key : CapFree.keydata k) (irr : d.irregular)
    (corner : ∃ x∈polygonCorners k.sides, GaloisCorner k (vertexCounts d.pieces x)) :
    CanonicalQ k := by
  obtain ⟨x,hx,gal⟩ := corner
  exact large_canonical_of_one_corner k d hn key irr ⟨x,hx,
    CornerArithmetic.cap_above_420 k _ hn key.1 (key.1.trans_le key.2.1)
      ((key.1.trans_le key.2.1).trans_le key.2.2.1) key.2.2.2 gal⟩

end RegularPolygonTiling
