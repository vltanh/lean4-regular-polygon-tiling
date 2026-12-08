module

public import RegularPolygonTiling.HalfCornerTemplates

@[expose] public section
namespace RegularPolygonTiling.HalfCorner

/-- The coefficients describe three angles by H n a = A n + U. In the
positive-constant cases the local incidence equations separate into their
two integer coefficients. Summing the second coefficient over all vertices
then contradicts the strictly negative contribution of an original corner. -/
theorem frozen_impossible {ι : Type*} {n : ℕ} (hn : 421 ≤ n) (M : Finset ι) (v : ι → Counts)
    (a b c : ℚ) (balanceP : (∑ i∈M, ((v i).p:ℤ))=∑ i∈M,((v i).r:ℤ))
    (balanceQ : (∑ i∈M, ((v i).q:ℤ))=∑ i∈M,((v i).r:ℤ))
    (weight : ∀ i∈M, (v i).p*a+(v i).q*b+(v i).r*c∈[cornerAngle n,1,2])
    (corner : ∃ i∈M, (v i).p*a+(v i).q*b+(v i).r*c=cornerAngle n)
    (H A B C U V W : ℤ) (hH : 2 ≤ H ∧ H ≤ 14)
    (constant : H ≤ 10*A ∧ H ≤ 10*B ∧ H ≤ 10*C)
    (slopes : (-14 ≤ U ∧ U ≤ 14) ∧ (-14 ≤ V ∧ V ≤ 14) ∧ (-14 ≤ W ∧ W ≤ 14))
    (sum : U+V+W=0)
    (ha : (H:ℚ)*n*a=A*(n:ℚ)+U) (hb : (H:ℚ)*n*b=B*(n:ℚ)+V)
    (hc : (H:ℚ)*n*c=C*(n:ℚ)+W) : False := by
  classical
  have nn : (421:ℚ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℚ) := by linarith
  have hh : (2:ℚ) ≤ H := by exact_mod_cast hH.1
  have floor (x : ℚ) (K J : ℤ) (ck : H ≤ 10*K) (sl : -14 ≤ J)
      (eq : (H:ℚ)*n*x=K*(n:ℚ)+J) : 1/12 < x := by
    have less : (1:ℚ) ≤ 12*(K:ℚ)-H := by exact_mod_cast (show 1 ≤ 12*K-H by omega)
    have low : (-14:ℚ) ≤ J := by exact_mod_cast sl
    have m := mul_le_mul_of_nonneg_right less np.le
    by_contra! le
    have big := mul_le_mul_of_nonneg_left le (mul_nonneg (by linarith : 0 ≤ (H:ℚ)) np.le)
    nlinarith only [big,eq,low,m,nn]
  have fa := floor a A U constant.1 slopes.1.1 ha
  have fb := floor b B V constant.2.1 slopes.2.1.1 hb
  have fc := floor c C W constant.2.2 slopes.2.2.1 hc
  let score (i : ι) : ℤ := (v i).p*U+(v i).q*V+(v i).r*W
  have separate (i : ι) (T t : ℤ) (small : -2 ≤ t ∧ t ≤ 0)
      (atMost : (v i).p*a+(v i).q*b+(v i).r*c ≤ 2)
      (exactRow : ((v i).p*a+(v i).q*b+(v i).r*c)*(n:ℚ)=T*(n:ℚ)+t) :
      score i=H*t := by
    have boundQ : ((v i).p:ℚ)+(v i).q+(v i).r ≤ 24 := by
      nlinarith only [atMost,mul_le_mul_of_nonneg_left fa.le (Nat.cast_nonneg (v i).p : (0:ℚ) ≤ _),
        mul_le_mul_of_nonneg_left fb.le (Nat.cast_nonneg (v i).q : (0:ℚ) ≤ _),
        mul_le_mul_of_nonneg_left fc.le (Nat.cast_nonneg (v i).r : (0:ℚ) ≤ _)]
    have bound : ((v i).p:ℤ)+(v i).q+(v i).r ≤ 24 := by exact_mod_cast boundQ
    let K : ℤ := (v i).p*A+(v i).q*B+(v i).r*C-H*T
    have eq : K*(n:ℤ)=H*t-score i := by
      apply (Int.cast_inj (α:=ℚ)).mp
      dsimp only [K,score]
      push_cast
      linear_combination (H:ℚ)*exactRow-((v i).p:ℚ)*ha-((v i).q:ℚ)*hb-((v i).r:ℚ)*hc
    have low (u : ℕ) (z : ℤ) (sz : -14 ≤ z) : -14*(u:ℤ) ≤ u*z := by
      simpa only [mul_comm (-14) (u:ℤ)] using mul_le_mul_of_nonneg_left sz (Int.natCast_nonneg u)
    have high (u : ℕ) (z : ℤ) (sz : z ≤ 14) : (u:ℤ)*z ≤ 14*u := by
      simpa only [mul_comm (14:ℤ) (u:ℤ)] using mul_le_mul_of_nonneg_left sz (Int.natCast_nonneg u)
    have sr : -336 ≤ score i ∧ score i ≤ 336 := by
      dsimp only [score]
      constructor
      · linarith only [bound,low (v i).p U slopes.1.1,low (v i).q V slopes.2.1.1,
          low (v i).r W slopes.2.2.1]
      · linarith only [bound,high (v i).p U slopes.1.2,high (v i).q V slopes.2.1.2,
          high (v i).r W slopes.2.2.2]
    have ts : -28 ≤ H*t ∧ H*t ≤ 0 := by
      have h₁ := mul_le_mul_of_nonneg_left small.1 (show 0 ≤ H by omega)
      have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ H by omega) small.2
      constructor <;> linarith [hH.2]
    have ni : (421:ℤ) ≤ n := by exact_mod_cast hn
    have kn : K=0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with neg|pos
      · have h := mul_le_mul_of_nonneg_right (show K≤-1 by omega) (Int.natCast_nonneg n)
        linarith [sr.1,sr.2,ts.1,ts.2]
      · have h := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (Int.natCast_nonneg n)
        linarith [sr.1,sr.2,ts.1,ts.2]
    rw [kn,zero_mul] at eq
    omega
  have nc : cornerAngle n ≤ 2 := by unfold cornerAngle; linarith [div_pos two_pos np]
  have cut (i : ι) (e : (v i).p*a+(v i).q*b+(v i).r*c=cornerAngle n) : score i=H*(-2) := by
    apply separate i 1 (-2) (by decide) (e.le.trans nc)
    rw [e,cornerAngle]; field_simp [np.ne']; ring
  have all (i : ι) (hi : i∈M) : score i ≤ 0 := by
    have e := weight i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with h|h|h
    · rw [cut i h]; omega
    · rw [separate i 1 0 (by decide) (by rw [h]; norm_num) (by rw [h]; norm_num),mul_zero]
    · rw [separate i 2 0 (by decide) (by rw [h]) (by rw [h]; norm_num),mul_zero]
  obtain ⟨i,hi,cornerAt⟩ := corner
  have neg := Finset.sum_lt_sum all ⟨i,hi,by rw [cut i cornerAt]; omega⟩
  have zero : ∑ i∈M,score i=0 := by
    simp only [score,Finset.sum_add_distrib,← Finset.sum_mul]
    rw [balanceP,balanceQ]
    linear_combination (∑ i∈M,((v i).r:ℤ))*sum
  simpa only [zero,Finset.sum_const_zero,lt_self_iff_false] using neg

end RegularPolygonTiling.HalfCorner
