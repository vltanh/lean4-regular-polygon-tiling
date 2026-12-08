module

public import RegularPolygonTiling.CapFreeIncidence

@[expose] public section
namespace RegularPolygonTiling

namespace HalfCorner

/-- Row-and-weight choices for a specified half-corner angle. The first and
last multiplicities are bounded by that angle and its larger complement. -/
def templates (n : ℕ) : List Key :=
  let a := cornerAngle n/2
  (List.range 5).flatMap fun (p : ℕ) => (List.range 8).flatMap fun r =>
    (List.range r).flatMap fun (q : ℕ) => [cornerAngle n,(1:ℚ),2].filterMap fun T =>
      let c := (T-q-((p:ℚ)-q)*a)/((r:ℚ)-q)
      let b := 1-a-c
      if 0 < b ∧ b ≤ c then some (pack n a b c) else none

theorem small_row {ι : Type*} (M : Finset ι) (f g : ι→ℕ)
    (balance : (∑ x∈M, f x)=∑ x∈M,g x)
    (unpaired : ∃ x∈M, f x≠g x) : ∃ x∈M, f x < g x := by
  by_contra! no
  obtain ⟨x,hx,ne⟩ := unpaired
  have lt : g x < f x := lt_of_le_of_ne (no x hx) ne.symm
  exact (Finset.sum_lt_sum no ⟨x,hx,lt⟩).ne balance.symm

theorem row_bounds (n p q r : ℕ) (a b c T : ℚ) (hn : 25 ≤ n)
    (ha : a=cornerAngle n/2) (bp : 0 < b) (bc : b ≤ c) (sum : a+b+c=1)
    (eq : (p:ℚ)*a+(q:ℚ)*b+(r:ℚ)*c=T)
    (target : T∈[cornerAngle n,(1:ℚ),2]) (qr : q < r) :
    p < 5 ∧ r < 8 := by
  have np : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have amin : (2:ℚ)/5 < a := by
    rw [ha,cornerAngle]
    have bound : 2/(n:ℚ) < 1/5 := (div_lt_iff₀ np).2 (by
      have : (25:ℚ) ≤ n := by exact_mod_cast hn
      linarith)
    linarith
  have amax : a < 1/2 := by rw [ha,cornerAngle]; linarith [div_pos two_pos np]
  have cmin : 1/4 < c := by linarith
  have ulim : T ≤ 2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at target
    rcases target with h|h|h
    · rw [h,cornerAngle]
      linarith [div_pos two_pos np]
    · rw [h]; norm_num
    · rw [h]
  have pc : p < 5 := by
    by_contra! h
    have lb := mul_le_mul_of_nonneg_right (show (5:ℚ) ≤ p by exact_mod_cast h) (by linarith : 0 ≤ a)
    nlinarith [mul_nonneg (Nat.cast_nonneg q) bp.le,mul_nonneg (Nat.cast_nonneg r) (bp.trans_le bc).le]
  have rc : r < 8 := by
    by_contra! h
    have lb := mul_le_mul_of_nonneg_right (show (8:ℚ) ≤ r by exact_mod_cast h) (bp.trans_le bc).le
    nlinarith [mul_nonneg (Nat.cast_nonneg p) (by linarith : 0 ≤ a),mul_nonneg (Nat.cast_nonneg q) bp.le]
  exact ⟨pc,rc⟩

private theorem put (n p q r : ℕ) (a b c T : ℚ) (hn : 25 ≤ n)
    (ha : a=cornerAngle n/2) (bp : 0 < b) (bc : b ≤ c) (sum : a+b+c=1)
    (eq : (p:ℚ)*a+(q:ℚ)*b+(r:ℚ)*c=T)
    (target : T∈[cornerAngle n,(1:ℚ),2]) (qr : q < r) :
    pack n a b c∈templates n := by
  obtain ⟨pc,rc⟩ := row_bounds n p q r a b c T hn ha bp bc sum eq target qr
  have cform : (T-q-((p:ℚ)-q)*a)/((r:ℚ)-q)=c := by
    apply (div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast qr.ne'))).2
    linear_combination -eq + (q:ℚ)*sum
  have bform : 1-a-c=b := by linarith
  simp only [templates,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  refine ⟨p,pc,r,rc,q,qr,T,target,?_⟩
  rw [← ha,cform,bform,if_pos ⟨bp,bc⟩]

end HalfCorner

/-- If any angle equals half the polygon angle, at every large order a
bounded list of row templates contains the exact normalized angle triple.
Original corners may have any multiplicity. -/
theorem half_corner_templates (k : Key) (d : LabelledDissection k) (hn : 25 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator ∧
      pack k.sides k.qa k.qb k.qc=k) (irr : d.irregular)
    (half : k.qa=cornerAngle k.sides/2 ∨ k.qb=cornerAngle k.sides/2 ∨ k.qc=cornerAngle k.sides/2) :
    k∈HalfCorner.templates k.sides := by
  let M := tilingVertices k.sides d.pieces
  let v := vertexCounts d.pieces
  let S := CapFree.asSystem k d (show AllowedOrder k.sides by
    unfold AllowedOrder; omega) ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1⟩ irr
  have sum : k.qa+k.qb+k.qc=1 := S.sum
  have ab : k.qa ≤ k.qb := S.ab
  have bc : k.qb ≤ k.qc := S.bc
  have ap : 0 < k.qa := S.positive
  have weight (i : Point) (hi : i∈M) :
      ((v i).p:ℚ)*k.qa+((v i).q:ℚ)*k.qb+((v i).r:ℚ)*k.qc∈[cornerAngle k.sides,1,2] :=
    S.weight i hi
  have ⟨p,q,r⟩ := total_vertex_counts k.sides d.pieces
  rcases half with first|second|third
  · have bound : 2/(k.sides:ℚ) < 1/3 := (div_lt_iff₀ (by exact_mod_cast (show 0 < k.sides by omega))).2 (by
      have : (25:ℚ) ≤ k.sides := by exact_mod_cast hn
      linarith)
    unfold cornerAngle at first
    linarith
  · obtain ⟨i,hi,lt⟩ := HalfCorner.small_row M (fun x => (v x).p) (fun x => (v x).r)
      (p.trans r.symm) (by obtain ⟨x,hx,ne⟩ := irr.2.2; exact ⟨x,hx,ne.symm⟩)
    let T := ((v i).p:ℚ)*k.qa+((v i).q:ℚ)*k.qb+((v i).r:ℚ)*k.qc
    have inList := HalfCorner.put k.sides (v i).q (v i).p (v i).r k.qb k.qa k.qc T hn
      second ap (ab.trans bc) (by linarith) (by dsimp [T]; ring) (weight i hi) lt
    simpa only [pack_swap k.sides k.qa k.qb k.qc,key.2.2.2.2] using inList
  · obtain ⟨i,hi,lt⟩ := HalfCorner.small_row M (fun x => (v x).p) (fun x => (v x).q)
      (p.trans q.symm) irr.1
    let T := ((v i).p:ℚ)*k.qa+((v i).q:ℚ)*k.qb+((v i).r:ℚ)*k.qc
    have inList := HalfCorner.put k.sides (v i).r (v i).p (v i).q k.qc k.qa k.qb T hn
      third ap ab (by linarith) (by dsimp [T]; ring) (weight i hi) lt
    simpa only [pack_cycle k.sides k.qa k.qb k.qc,key.2.2.2.2] using inList

end RegularPolygonTiling
