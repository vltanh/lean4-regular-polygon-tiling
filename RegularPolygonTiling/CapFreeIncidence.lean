module

public import RegularPolygonTiling.IncidenceRank

@[expose] public section
namespace RegularPolygonTiling.CapFree

/-- Complete local angle equations of an irregular dissection. The angles
and the row equations are in units of π. -/
structure System (ι : Type*) (n : ℕ) where
  M : Finset ι
  v : ι → Counts
  a : ℚ
  b : ℚ
  c : ℚ
  positive : 0 < a
  ab : a ≤ b
  bc : b ≤ c
  sum : a+b+c=1
  balanceP : (∑ i ∈ M, ((v i).p : ℚ)) = ∑ i ∈ M, ((v i).r : ℚ)
  balanceQ : (∑ i ∈ M, ((v i).q : ℚ)) = ∑ i ∈ M, ((v i).r : ℚ)
  weight : ∀ i ∈ M, (v i).p*a+(v i).q*b+(v i).r*c ∈ [cornerAngle n,1,2]
  rank : ∃ i ∈ M, ∃ j ∈ M, (v i).rankDet (v j) ≠ 0

variable {ι : Type*} {n : ℕ}

def System.t (S : System ι n) (i : ι) : ℚ :=
  (S.v i).p*S.a+(S.v i).q*S.b+(S.v i).r*S.c

/-- On the affine line a=0, the incidence equations cannot even all be
underestimates. Balance makes the sum of the estimates equal to the original
sum. Equality at all rows would contradict the independent minor. -/
theorem System.violated (S : System ι n) (x : ℚ) :
    ∃ i ∈ S.M, S.t i < (S.v i).r + (((S.v i).q:ℚ)-(S.v i).r)*x := by
  classical
  let F (i : ι) : ℚ := (S.v i).r + (((S.v i).q:ℚ)-(S.v i).r)*x
  have sums : ∑ i ∈ S.M, F i = ∑ i ∈ S.M, S.t i := by
    simp only [F,t,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
      S.balanceP,S.balanceQ,sub_self,zero_mul,add_zero]
    have eq := S.sum
    linear_combination -(∑ i ∈ S.M, ((S.v i).r:ℚ)) * eq
  by_contra! all
  have exactAt (i : ι) (hi : i ∈ S.M) : F i = S.t i := by
    apply le_antisymm (all i hi)
    by_contra! h
    exact (Finset.sum_lt_sum all ⟨i,hi,h⟩).ne sums
  have rel (i : ι) (hi : i∈S.M) :
      (((S.v i).p:ℚ)-(S.v i).r)*S.a + (((S.v i).q:ℚ)-(S.v i).r)*(S.b-x)=0 := by
    have e := exactAt i hi
    unfold F t at e
    linear_combination -e - (S.v i).r*S.sum
  obtain ⟨u,hu,v,hv,hdet⟩ := S.rank
  apply hdet
  exact (mul_eq_zero.mp (show (S.v u).rankDet (S.v v)*S.a=0 by
    unfold Counts.rankDet
    linear_combination (((S.v v).q:ℚ)-(S.v v).r)*rel u hu -
      (((S.v u).q:ℚ)-(S.v u).r)*rel v hv)).resolve_right S.positive.ne'

theorem System.third_bound (S : System ι n) (hn : 3 ≤ n) (i : ι) (hi : i ∈ S.M) :
    S.t i ≤ 2 ∧ (S.v i).r ≤ 6 ∧ (S.v i).q ≤ 2*max n 6 := by
  have nr : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have dc : cornerAngle n < 1 := by unfold cornerAngle; linarith [div_pos two_pos nr]
  have B : 0 < S.b := S.positive.trans_le S.ab
  have C : 0 < S.c := B.trans_le S.bc
  have rlimit (j : ι) : (S.v j).r*S.c ≤ S.t j := by
    unfold t
    linarith [mul_nonneg (Nat.cast_nonneg (S.v j).p) S.positive.le,
      mul_nonneg (Nat.cast_nonneg (S.v j).q) B.le]
  have qlimit (j : ι) : (S.v j).q*S.b ≤ S.t j := by
    unfold t
    linarith [mul_nonneg (Nat.cast_nonneg (S.v j).p) S.positive.le,
      mul_nonneg (Nat.cast_nonneg (S.v j).r) C.le]
  have target (j : ι) (hj : j∈S.M) :
      S.t j=cornerAngle n ∨ S.t j=1 ∨ S.t j=2 := by
    simpa only [System.t,List.mem_cons,List.not_mem_nil,or_false] using S.weight j hj
  have lim : S.t i ≤ 2 := by rcases target i hi with e|e|e <;> rw [e] <;> linarith
  have cr : 1 ≤ 3*S.c := by linarith [S.sum,S.ab,S.bc]
  have rsmall : ((S.v i).r:ℚ) ≤ 6 := by
    nlinarith [rlimit i,mul_le_mul_of_nonneg_right cr (Nat.cast_nonneg (S.v i).r)]
  obtain ⟨j,hj,viol⟩ := S.violated 0
  simp only [mul_zero,add_zero] at viol
  have KM : (6:ℚ) ≤ (max n 6:ℕ) := by exact_mod_cast le_max_right n 6
  have KN : (n:ℚ) ≤ (max n 6:ℕ) := by exact_mod_cast le_max_left n 6
  have angle : 1 ≤ S.b*(max n 6:ℕ) := by
    rcases target j hj with corner|flat|full
    · have δpos : 0 < cornerAngle n := by
        unfold cornerAngle
        exact sub_pos.mpr ((div_lt_one nr).2 (by exact_mod_cast (show 2 < n by omega)))
      have one : 1 ≤ (S.v j).r := by
        have e : cornerAngle n < (S.v j).r := by simpa only [corner] using viol
        have h : 0 < (S.v j).r := by exact_mod_cast (δpos.trans e)
        omega
      have h : S.c ≤ cornerAngle n := by
        calc
          S.c = 1*S.c := (one_mul _).symm
          _ ≤ (S.v j).r * S.c := mul_le_mul_of_nonneg_right (by exact_mod_cast one) C.le
          _ ≤ _ := (rlimit j).trans_eq corner
      unfold cornerAngle at h
      have turn : 2/(n:ℚ) ≤ 2*S.b := by linarith [S.sum,S.ab]
      have e := (div_le_iff₀ nr).mp turn
      nlinarith [mul_le_mul_of_nonneg_left KN B.le]
    · have count : 2 ≤ (S.v j).r := by
        rw [flat] at viol
        have h : 1 < (S.v j).r := by exact_mod_cast viol
        omega
      have h := mul_le_mul_of_nonneg_right (show (2:ℚ) ≤ (S.v j).r by exact_mod_cast count) C.le
      nlinarith [rlimit j,S.sum,S.ab,mul_le_mul_of_nonneg_left KM B.le]
    · have count : 3 ≤ (S.v j).r := by
        rw [full] at viol
        have h : 2 < (S.v j).r := by exact_mod_cast viol
        omega
      have h := mul_le_mul_of_nonneg_right (show (3:ℚ) ≤ (S.v j).r by exact_mod_cast count) C.le
      nlinarith [rlimit j,S.sum,S.ab,mul_le_mul_of_nonneg_left KM B.le]
  have qi := mul_le_mul_of_nonneg_right angle (Nat.cast_nonneg (S.v i).q : (0:ℚ) ≤ _)
  have qm := mul_le_mul_of_nonneg_right ((qlimit i).trans lim)
    (Nat.cast_nonneg (max n 6) : (0:ℚ) ≤ _)
  refine ⟨lim,by exact_mod_cast rsmall,?_⟩
  exact_mod_cast (show ((S.v i).q:ℚ) ≤ 2*(max n 6:ℕ) by nlinarith only [qi,qm])

private theorem System.lower_exists (S : System ι n) : ∃ i∈S.M, (S.v i).q < (S.v i).r := by
  by_contra! ge
  have all (i : ι) (hi : i∈S.M) : (S.v i).q=(S.v i).r := by
    apply le_antisymm _ (ge i hi)
    by_contra! lt
    have ineq (j : ι) (hj : j∈S.M) : ((S.v j).r:ℚ) ≤ (S.v j).q := by exact_mod_cast ge j hj
    have h := Finset.sum_lt_sum ineq ⟨i,hi,(by exact_mod_cast lt)⟩
    exact h.ne S.balanceQ.symm
  obtain ⟨u,hu,v,hv,ne⟩ := S.rank
  apply ne
  simp [Counts.rankDet,all u hu,all v hv]

/-- Either a row with q=r already isolates a positive first angle, or the
maximum of the lower scalar thresholds meets an incompatible upper row.
The sign of the second determinant gives bounds on *both* first counts. -/
theorem System.witness (S : System ι n) :
    (∃ i∈S.M, (S.v i).q = (S.v i).r ∧ (S.v i).p < (S.v i).r ∧
       S.t i < (S.v i).r ∧ ∃ j∈S.M, (S.v j).q < (S.v j).r) ∨
    ∃ i∈S.M, ∃ j∈S.M, (S.v i).q < (S.v i).r ∧ (S.v j).r < (S.v j).q ∧
      (S.v i).rankDet (S.v j) < 0 := by
  classical
  by_cases eq : ∃ i∈S.M, (S.v i).q=(S.v i).r ∧ S.t i < (S.v i).r
  · obtain ⟨i,hi,e,bad⟩ := eq
    left
    refine ⟨i,hi,e,?_,bad,S.lower_exists⟩
    have h : ((S.v i).p:ℚ) < (S.v i).r := by
      by_contra! no
      have lower := mul_le_mul_of_nonneg_right no S.positive.le
      unfold t at bad
      rw [e] at bad
      nlinarith only [lower,bad,congrArg (fun z : ℚ => (S.v i).r*z) S.sum]
    exact_mod_cast h
  · right
    let L := S.M.filter (fun i => (S.v i).q < (S.v i).r)
    let bound (i : ι) : ℚ := ((S.v i).r-S.t i) / (((S.v i).r:ℚ)-(S.v i).q)
    obtain ⟨v,hv,vr⟩ := S.lower_exists
    obtain ⟨i,hLi,hmax⟩ := L.exists_max_image bound ⟨v,Finset.mem_filter.mpr ⟨hv,vr⟩⟩
    obtain ⟨hi,iq⟩ := Finset.mem_filter.mp hLi
    let x := bound i
    obtain ⟨j,hj,viol⟩ := S.violated x
    have high : (S.v j).r < (S.v j).q := by
      by_contra! no
      rcases no.eq_or_lt with e|lt
      · rw [e,sub_self,zero_mul,add_zero] at viol
        exact eq ⟨j,hj,e,viol⟩
      · have lb := hmax j (Finset.mem_filter.mpr ⟨hj,lt⟩)
        have pos : (0:ℚ) < (S.v j).r-(S.v j).q := sub_pos.mpr (by exact_mod_cast lt)
        have z := (div_le_iff₀ pos).mp (show bound j ≤ x from lb)
        nlinarith only [viol,z]
    refine ⟨i,hi,j,hj,iq,high,?_⟩
    have pos : (0:ℚ) < (S.v i).r-(S.v i).q := sub_pos.mpr (by exact_mod_cast iq)
    have loweq : (S.v i).r-S.t i = x*(((S.v i).r:ℚ)-(S.v i).q) :=
      ((div_eq_iff pos.ne').mp (show bound i=x from rfl))
    have v := mul_lt_mul_of_pos_right viol pos
    unfold t at loweq v
    suffices bad : (S.v i).rankDet (S.v j) * S.a < 0 from
      lt_of_not_ge (fun h => bad.not_ge (mul_nonneg h S.positive.le))
    unfold Counts.rankDet
    have hsumI := congrArg (fun z : ℚ => (S.v i).r*z) S.sum
    have hsumJ := congrArg (fun z : ℚ => (S.v j).r*z) S.sum
    linear_combination v - (((S.v j).q:ℚ)-(S.v j).r)*loweq -
      (((S.v j).q:ℚ)-(S.v j).r)*hsumI - (((S.v i).r:ℚ)-(S.v i).q)*hsumJ

noncomputable section

def keydata (k : Key) : Prop :=
  0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator

theorem expands (k : Key) (v : Counts) :
    (v.p:ℚ)*k.qa+(v.q:ℚ)*k.qb+(v.r:ℚ)*k.qc=v.weight k := by
  simp only [Key.qa,Key.qb,Key.qc,Counts.weight,Nat.cast_add,Nat.cast_mul]
  ring

def asSystem (k : Key) (d : LabelledDissection k) (hn : AllowedOrder k.sides)
    (key : keydata k) (irr : d.irregular) : System Point k.sides where
  M := tilingVertices k.sides d.pieces
  v := vertexCounts d.pieces
  a := k.qa
  b := k.qb
  c := k.qc
  positive := by
    obtain ⟨a,_,_,_⟩ := key
    exact div_pos (by exact_mod_cast a) (by exact_mod_cast (show 0 < k.denominator by omega))
  ab := div_le_div_of_nonneg_right (by exact_mod_cast key.2.1) (Nat.cast_nonneg _)
  bc := div_le_div_of_nonneg_right (by exact_mod_cast key.2.2.1) (Nat.cast_nonneg _)
  sum := by
    obtain ⟨a,_,_,t⟩ := key
    have den : (k.denominator:ℚ)≠0 := by exact_mod_cast (show k.denominator≠0 by omega)
    unfold Key.qa Key.qb Key.qc
    rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,t,div_self den]
  balanceP := by
    obtain ⟨p,_,r⟩ := total_vertex_counts k.sides d.pieces
    exact_mod_cast (p.trans r.symm)
  balanceQ := by
    obtain ⟨_,q,r⟩ := total_vertex_counts k.sides d.pieces
    exact_mod_cast (q.trans r.symm)
  weight := by
    intro i hi
    obtain ⟨corn,non⟩ := labelled_vertex_weights k d hn.1
    rw [expands]
    by_cases ci : i∈polygonCorners k.sides
    · simp [(corn i ci).2]
    · rcases non i hi ci with h|h <;> simp [h]
  rank := by
    let E : RealDissection k.sides := ⟨d.prototype,d.nd,d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
    exact irregular_incidence_rank k.sides hn E irr

end

end RegularPolygonTiling.CapFree
