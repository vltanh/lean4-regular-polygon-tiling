module

public import RegularPolygonTiling.RationalIncidence

@[expose] public section
noncomputable section
namespace RegularPolygonTiling

/-- In a rank-one system choose a corner whose three counts, after
reordering, satisfy H < F < G. A second vertex exists with G < H by global
balance. Subtracting its common minimum gives the two rows (P,Q,0) and
(S,0,T). -/
private theorem ordered_rank_contradiction {ι : Type*} (M : Finset ι)
    (F G H : ι → ℕ) (X Y Z : ℝ) (xp : 0 < X) (yp : 0 < Y) (zp : 0 < Z)
    (sum : X+Y+Z=1) (tot : ∑ j ∈ M,G j = ∑ j ∈ M,H j)
    (i : ι) (hi : i∈M) (h₁ : H i < F i) (h₂ : F i < G i)
    (low : (F i:ℝ)*X+(G i:ℝ)*Y+(H i:ℝ)*Z < 1)
    (all : ∀ j∈M, (F j:ℝ)*X+(G j:ℝ)*Y+(H j:ℝ)*Z ≤ 1 ∨
      (F j:ℝ)*X+(G j:ℝ)*Y+(H j:ℝ)*Z=2)
    (rank : ∀ j∈M, ((F i:ℝ)-H i)*((G j:ℝ)-H j)-((G i:ℝ)-H i)*((F j:ℝ)-H j)=0) : False := by
  classical
  have h0 : H i=0 := by
    by_contra nz
    have l : (1:ℝ) ≤ H i := by exact_mod_cast (show 1 ≤ H i by omega)
    have p : (1:ℝ) ≤ F i := by exact_mod_cast (show 1 ≤ F i by omega)
    have q : (1:ℝ) ≤ G i := by exact_mod_cast (show 1 ≤ G i by omega)
    linarith [mul_le_mul_of_nonneg_right p xp.le,mul_le_mul_of_nonneg_right q yp.le,
      mul_le_mul_of_nonneg_right l zp.le]
  have cross : ∃ j∈M, G j < H j := by
    by_contra! fail
    have strict : (∑ j∈M,H j) < ∑ j∈M,G j := Finset.sum_lt_sum fail ⟨i,hi,h₁.trans h₂⟩
    omega
  obtain ⟨j,hj,hg⟩ := cross
  let P := F i
  let Q := G i
  let T := H j-G j
  let S := F j-G j
  have pp : 0 < P := by dsimp [P]; omega
  have pq : P < Q := h₂
  have q2 : 2 ≤ Q := by omega
  have rp : (0:ℝ) < P := by exact_mod_cast pp
  have rpq : (P:ℝ) < Q := by exact_mod_cast pq
  have rq : (0:ℝ) < Q := by linarith
  have gt' : (G j:ℝ) < H j := by exact_mod_cast hg
  have de := rank j hj
  rw [h0,Nat.cast_zero,sub_zero,sub_zero] at de
  change (P:ℝ)*((G j:ℝ)-H j)-(Q:ℝ)*((F j:ℝ)-H j)=0 at de
  have gf' : (G j:ℝ) < F j := by
    apply (mul_lt_mul_iff_right₀ rq).mp
    nlinarith [mul_pos (sub_pos.mpr rpq) (sub_pos.mpr gt')]
  have fh' : (F j:ℝ) < H j := by
    apply (mul_lt_mul_iff_right₀ rq).mp
    nlinarith [mul_pos rp (sub_pos.mpr gt')]
  have gf : G j < F j := by exact_mod_cast gf'
  have fh : F j < H j := by exact_mod_cast fh'
  have st : 0 < S ∧ S < T := by dsimp [S,T]; omega
  have t2 : 2 ≤ T := by omega
  have sr : (S:ℝ)=(F j:ℝ)-G j := Nat.cast_sub gf.le
  have tr : (T:ℝ)=(H j:ℝ)-G j := Nat.cast_sub hg.le
  have detrel : (P:ℝ)*T+S*Q=Q*T := by rw [sr,tr]; linear_combination -de
  have detnat : P*T+S*Q=Q*T := by exact_mod_cast detrel
  let A := (P:ℝ)*X+(Q:ℝ)*Y
  let B := (S:ℝ)*X+(T:ℝ)*Z
  have la : A < 1 := by simpa only [h0,Nat.cast_zero,zero_mul,add_zero,A,P,Q] using low
  have total : (F j:ℝ)*X+(G j:ℝ)*Y+(H j:ℝ)*Z=(G j:ℝ)+B := by
    dsimp only [B]; rw [sr,tr]; linear_combination (G j:ℝ)*sum
  have w := all j hj
  rw [total] at w
  have lb : B ≤ 2 := by rcases w with w|w <;> linarith [Nat.cast_nonneg (α := ℝ) (G j)]
  have identity : (T:ℝ)*A+Q*B=Q*T := by
    dsimp only [A,B]
    linear_combination X*detrel + ((Q:ℝ)*T)*sum
  have rt : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have bounds : ((Q:ℝ)-1)*((T:ℝ)-2) < 2 := by
    nlinarith [mul_lt_mul_of_pos_left la rt,mul_le_mul_of_nonneg_left lb rq.le]
  have qt : (2:ℝ) ≤ Q := by exact_mod_cast q2
  have cap : T ≤ 3 := by
    by_contra! big
    have rt' : (4:ℝ) ≤ T := by exact_mod_cast (show 4 ≤ T by omega)
    have le := mul_le_mul (show (1:ℝ) ≤ Q-1 by linarith) (show (2:ℝ) ≤ T-2 by linarith)
      (by norm_num : (0:ℝ) ≤ 2) (by linarith : (0:ℝ) ≤ Q-1)
    linarith
  have two : T=2 := by
    by_contra no
    have three : T=3 := by omega
    rw [three] at bounds detnat
    norm_num at bounds
    have qtwo : Q=2 := by
      apply Nat.le_antisymm _ q2
      by_contra! big
      have z : (3:ℝ) ≤ Q := by exact_mod_cast (show 3 ≤ Q by omega)
      linarith
    have pone : P=1 := by omega
    rw [qtwo,pone] at detnat; omega
  have so : S=1 := by omega
  have double : Q=2*P := by rw [two,so] at detnat; omega
  have dr : (Q:ℝ)=2*P := by exact_mod_cast double
  have small : X+2*Y < 1 := by
    have pp1 : (1:ℝ) ≤ P := by exact_mod_cast pp
    have xy : 0 ≤ X+2*Y := by linarith
    have est := mul_le_mul_of_nonneg_right pp1 xy
    dsimp only [A] at la; rw [dr] at la; nlinarith
  have wide : 1 < B ∧ B < 2 := by
    dsimp only [B]; rw [so,two]; push_cast
    constructor <;> linarith
  rcases w with w|w
  · linarith [Nat.cast_nonneg (α := ℝ) (G j),wide.1]
  · by_cases zero : G j=0
    · rw [zero,Nat.cast_zero,zero_add] at w; linarith [wide.2]
    · have p : (1:ℝ) ≤ G j := by exact_mod_cast (show 1 ≤ G j by omega)
      linarith [wide.1]


/-- Laczkovich's incidence rank lemma in the convex regular-polygon case.
Only ordinary vertex angle sums and equality of the three global counts
are used. -/
theorem irregular_incidence_rank : IrregularIncidenceRankLaw := by
  classical
  intro N hn d irr
  let M := tilingVertices N d.pieces
  let P (x : Point) := (vertexCounts d.pieces x).p
  let Q (x : Point) := (vertexCounts d.pieces x).q
  let R (x : Point) := (vertexCounts d.pieces x).r
  let X := d.prototype.A
  let Y := d.prototype.B
  let Z := d.prototype.C
  let i := Fan.vertex N 0
  have ic : i∈polygonCorners N := Finset.mem_image.mpr ⟨⟨0,by have := hn.1; omega⟩,Finset.mem_univ _,rfl⟩
  have im : i∈M := Finset.mem_union_left _ ic
  have xp : 0 < X := angle_pos _ d.nd
  have rot (s : Triangle) (hs : s.nondegenerate) : (Triangle.mk s.q s.r s.p).nondegenerate := by
    apply sub_ne_zero.mp
    have eq : (Triangle.mk s.q s.r s.p).cross=s.cross := by unfold Triangle.cross; ring
    change (Triangle.mk s.q s.r s.p).cross≠0; rw [eq]; exact sub_ne_zero.mpr hs
  let t := Triangle.mk d.prototype.q d.prototype.r d.prototype.p
  let u := Triangle.mk t.q t.r t.p
  have nt : t.nondegenerate := rot d.prototype d.nd
  have yp : 0 < Y := angle_pos t nt
  have zp : 0 < Z := angle_pos u (rot t nt)
  have sum : X+Y+Z=1 := triangle_angle_sum _ d.nd
  have enough : (2:ℝ) < N := by exact_mod_cast (show 2 < N by have := hn.1; omega)
  have np : (0:ℝ) < N := by linarith
  have delta : 0 < 1-2/(N:ℝ) ∧ 1-2/(N:ℝ) < 1 :=
    ⟨sub_pos.mpr ((div_lt_one np).mpr enough),by linarith [div_pos two_pos np]⟩
  obtain ⟨corner,other⟩ := real_vertex_sums d hn.1
  have wi : (P i:ℝ)*X+(Q i:ℝ)*Y+(R i:ℝ)*Z=1-2/(N:ℝ) := corner i ic
  have low := wi.trans_lt delta.2
  have all (j : Point) (hj : j∈M) :
      (P j:ℝ)*X+(Q j:ℝ)*Y+(R j:ℝ)*Z ≤ 1 ∨ (P j:ℝ)*X+(Q j:ℝ)*Y+(R j:ℝ)*Z=2 := by
    by_cases c : j∈polygonCorners N
    · exact Or.inl ((corner j c).trans_le delta.2.le)
    · obtain ⟨b,hb,e⟩ := other j hj c
      change (P j:ℝ)*X+(Q j:ℝ)*Y+(R j:ℝ)*Z=(b:ℝ) at e
      rw [e]; interval_cases b <;> norm_num
  obtain ⟨ps,qs,rs⟩ := total_vertex_counts N d.pieces
  change ∑ j∈M,P j = d.count at ps
  change ∑ j∈M,Q j = d.count at qs
  change ∑ j∈M,R j = d.count at rs
  by_contra zero
  have no (j : Point) (hj : j∈M) :
      ((P i:ℝ)-R i)*((Q j:ℝ)-R j)-((Q i:ℝ)-R i)*((P j:ℝ)-R j)=0 := by
    have h : (vertexCounts d.pieces i).rankDet (vertexCounts d.pieces j)=0 := by
      by_contra ne
      exact zero ⟨i,im,j,hj,ne⟩
    unfold Counts.rankDet at h
    exact_mod_cast h
  have flat (a : P i=Q i) (b : Q i=R i) : False := by
    have e : (R i:ℝ)=1-2/(N:ℝ) := by
      rw [a,b,← mul_add,← mul_add,sum,mul_one] at wi
      exact wi
    by_cases r : R i=0
    · rw [r,Nat.cast_zero] at e; linarith [delta.1]
    · have ge : (1:ℝ) ≤ R i := by exact_mod_cast (show 1 ≤ R i by omega)
      linarith [delta.2]
  obtain ⟨⟨a,ha,pa⟩,⟨b,hb,qb⟩,⟨c,hc,rc⟩⟩ := irr
  change P a ≠ Q a at pa
  change Q b ≠ R b at qb
  change R c ≠ P c at rc
  have pq : P i≠Q i := by
    intro e
    have nz : (P i:ℝ)-(R i:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (show P i≠R i by
      intro eq; exact flat e (e.symm.trans eq)))
    have det := no a ha
    rw [← e] at det
    have eq := (mul_eq_zero.mp (show ((P i:ℝ)-R i)*((Q a:ℝ)-P a)=0 by linear_combination det)).resolve_left nz
    exact pa (by exact_mod_cast (sub_eq_zero.mp eq).symm)
  have qr : Q i≠R i := by
    intro e
    have nz : (P i:ℝ)-(R i:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (show P i≠R i by
      intro eq; exact flat (eq.trans e.symm) e))
    have det := no b hb
    rw [e,sub_self,zero_mul,sub_zero] at det
    exact qb (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left nz))
  have rp : R i≠P i := by
    intro e
    have nz : (Q i:ℝ)-(R i:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast qr)
    have det := no c hc
    rw [← e,sub_self,zero_mul,zero_sub,neg_eq_zero] at det
    exact rc (by exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left nz)).symm)
  have c0 : ¬ (R i < P i ∧ P i < Q i) := by
    rintro ⟨lo,hi⟩
    apply ordered_rank_contradiction M P Q R X Y Z xp yp zp
      (by simpa only [add_assoc,add_left_comm,add_comm] using sum) (qs.trans rs.symm) i im lo hi
      (by simpa only [add_assoc,add_left_comm,add_comm] using low)
      (fun j hj => by simpa only [add_assoc,add_left_comm,add_comm] using all j hj)
    intro j hj
    linear_combination (no j hj)
  have c1 : ¬ (Q i < P i ∧ P i < R i) := by
    rintro ⟨lo,hi⟩
    apply ordered_rank_contradiction M P R Q X Z Y xp zp yp
      (by simpa only [add_assoc,add_left_comm,add_comm] using sum) (rs.trans qs.symm) i im lo hi
      (by simpa only [add_assoc,add_left_comm,add_comm] using low)
      (fun j hj => by simpa only [add_assoc,add_left_comm,add_comm] using all j hj)
    intro j hj
    linear_combination -(no j hj)
  have c2 : ¬ (R i < Q i ∧ Q i < P i) := by
    rintro ⟨lo,hi⟩
    apply ordered_rank_contradiction M Q P R Y X Z yp xp zp
      (by simpa only [add_assoc,add_left_comm,add_comm] using sum) (ps.trans rs.symm) i im lo hi
      (by simpa only [add_assoc,add_left_comm,add_comm] using low)
      (fun j hj => by simpa only [add_assoc,add_left_comm,add_comm] using all j hj)
    intro j hj
    linear_combination -(no j hj)
  have c3 : ¬ (P i < Q i ∧ Q i < R i) := by
    rintro ⟨lo,hi⟩
    apply ordered_rank_contradiction M Q R P Y Z X yp zp xp
      (by simpa only [add_assoc,add_left_comm,add_comm] using sum) (rs.trans ps.symm) i im lo hi
      (by simpa only [add_assoc,add_left_comm,add_comm] using low)
      (fun j hj => by simpa only [add_assoc,add_left_comm,add_comm] using all j hj)
    intro j hj
    linear_combination (no j hj)
  have c4 : ¬ (Q i < R i ∧ R i < P i) := by
    rintro ⟨lo,hi⟩
    apply ordered_rank_contradiction M R P Q Z X Y zp xp yp
      (by simpa only [add_assoc,add_left_comm,add_comm] using sum) (ps.trans qs.symm) i im lo hi
      (by simpa only [add_assoc,add_left_comm,add_comm] using low)
      (fun j hj => by simpa only [add_assoc,add_left_comm,add_comm] using all j hj)
    intro j hj
    linear_combination (no j hj)
  have c5 : ¬ (P i < R i ∧ R i < Q i) := by
    rintro ⟨lo,hi⟩
    apply ordered_rank_contradiction M R Q P Z Y X zp yp xp
      (by simpa only [add_assoc,add_left_comm,add_comm] using sum) (qs.trans ps.symm) i im lo hi
      (by simpa only [add_assoc,add_left_comm,add_comm] using low)
      (fun j hj => by simpa only [add_assoc,add_left_comm,add_comm] using all j hj)
    intro j hj
    linear_combination -(no j hj)
  omega

/-- The three normalized angles of any irregular congruent tiling are rational.
The independent rows are obtained from the corner equations and global counts. -/
theorem irregular_angles_rational {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (irregular : d.irregular) :
    ∃ a b c : ℚ, (a:ℝ)=d.prototype.A ∧ (b:ℝ)=d.prototype.B ∧ (c:ℝ)=d.prototype.C := by
  exact rational_angles_of_independent_rows d hn.1 (irregular_incidence_rank n hn d irregular)

end RegularPolygonTiling
