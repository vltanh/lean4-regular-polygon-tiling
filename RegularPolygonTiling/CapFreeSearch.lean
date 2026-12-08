module

public import RegularPolygonTiling.CapFreeIncidence
public import RegularPolygonTiling.AreaSign
public import RegularPolygonTiling.ExtraAreaData

@[expose] public section
namespace RegularPolygonTiling.CapFree
noncomputable section

def targets (n : ℕ) : List ℚ := [cornerAngle n,1,2]

/-- Recover the first two angles from a nonsingular pair of rows. -/
def emit (n : ℕ) (v w : Counts) (t u : ℚ) : List Key :=
  let D := v.rankDet w
  let x := ((t-v.r)*((w.q:ℚ)-w.r)-((v.q:ℚ)-v.r)*(u-w.r))/D
  let y := (((v.p:ℚ)-v.r)*(u-w.r)-(t-v.r)*((w.p:ℚ)-w.r))/D
  if D ≠ 0 ∧ 0 < x ∧ x ≤ y ∧ y ≤ 1-x-y then [pack n x y (1-x-y)] else []

private theorem emits {ι : Type*} {n : ℕ} (S : System ι n) (i j : ι)
    (h : (S.v i).rankDet (S.v j) ≠ 0) :
    pack n S.a S.b S.c ∈ emit n (S.v i) (S.v j) (S.t i) (S.t j) := by
  let v := S.v i
  let w := S.v j
  let t := S.t i
  let u := S.t j
  have eq (z : ι) : S.t z - (S.v z).r =
      (((S.v z).p:ℚ)-(S.v z).r)*S.a + (((S.v z).q:ℚ)-(S.v z).r)*S.b := by
    unfold System.t
    linear_combination (S.v z).r*S.sum
  have a : ((t-v.r)*((w.q:ℚ)-w.r)-((v.q:ℚ)-v.r)*(u-w.r))/v.rankDet w = S.a := by
    apply (div_eq_iff h).2
    unfold Counts.rankDet
    change (S.t i - (S.v i).r)*_ - _*(S.t j - (S.v j).r)=_
    rw [eq,eq]; dsimp [v,w]; ring
  have b : (((v.p:ℚ)-v.r)*(u-w.r)-(t-v.r)*((w.p:ℚ)-w.r))/v.rankDet w = S.b := by
    apply (div_eq_iff h).2
    unfold Counts.rankDet
    change _*(S.t j - (S.v j).r) - (S.t i - (S.v i).r)*_=_
    rw [eq,eq]; dsimp [v,w]; ring
  have c : 1-S.a-S.b=S.c := by linarith [S.sum]
  change _ ∈ emit n v w t u
  simp only [emit,a,b,c]
  simp [show v.rankDet w ≠ 0 from h,S.positive,S.ab,S.bc]

def equalRowsAt (n r : ℕ) : List Key :=
  (List.range r).flatMap fun (p : ℕ) =>
    (targets n).flatMap fun t =>
      if t < (r : ℚ) then
        let a := ((r:ℚ)-t)/((r:ℚ)-p)
        (List.range 7).flatMap fun R => (List.range R).flatMap fun Q =>
          (List.range (⌊2/a⌋₊+1)).flatMap fun P =>
            (targets n).flatMap fun u => emit n ⟨p,r,r⟩ ⟨P,Q,R⟩ t u
      else []

def equalRows (n : ℕ) : List Key :=
  (List.range 7).flatMap (equalRowsAt n)

def oppositeRowsAt (n Q : ℕ) : List Key :=
  (List.range 7).flatMap fun r => (List.range r).flatMap fun q =>
    (List.range 7).flatMap fun R =>
      if R < Q then
        let h := r-q
        let H := Q-R
        let m := r*H+R*h
        (targets n).flatMap fun t => (targets n).flatMap fun u =>
          if (u-R)*h < ((r:ℚ)-t)*H then
            (List.range (m/H+1)).flatMap fun p =>
              (List.range ((m-p*H)/h+1)).flatMap fun P =>
                if p*H+P*h < m then emit n ⟨p,q,r⟩ ⟨P,Q,R⟩ t u else []
          else []
      else []

def oppositeRows (n : ℕ) : List Key :=
  (List.range (2*max n 6+1)).flatMap (oppositeRowsAt n)

/-- Exhaustive seed keys without a restriction on corner incidence. -/
def candidates (n : ℕ) : List Key :=
  equalRows n ++ oppositeRows n

private theorem mem_candidates (k : Key) (n : ℕ) :
    k∈candidates n ↔ k∈equalRows n ∨ k∈oppositeRows n := by
  exact List.mem_append

private theorem counts_eta (v : Counts) : (⟨v.p,v.q,v.r⟩ : Counts)=v := by cases v; rfl

theorem System.candidate {ι : Type*} {n : ℕ} (S : System ι n) (hn : 3 ≤ n) :
    pack n S.a S.b S.c ∈ candidates n := by
  rw [mem_candidates]
  rcases S.witness with ⟨i,hi,eq,pr,tr,j,hj,qr⟩ | ⟨i,hi,j,hj,lo,up,det⟩
  · left
    let v := S.v i; let w := S.v j
    obtain ⟨_,r₁,_⟩ := S.third_bound hn i hi
    obtain ⟨t₂,r₂,_⟩ := S.third_bound hn j hj
    change v.r ≤ 6 at r₁
    change w.r ≤ 6 at r₂
    have hpos : 0 < (v.r : ℚ)-v.p := sub_pos.mpr (by exact_mod_cast pr)
    have ea : ((v.r:ℚ)-S.t i)/((v.r:ℚ)-v.p) = S.a := by
      apply (div_eq_iff hpos.ne').2
      dsimp only [System.t,v]
      rw [eq]
      linear_combination -(S.v i).r*S.sum
    have pbound : w.p ≤ ⌊2/S.a⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ S.positive).2
      change (w.p:ℚ)*S.a + (w.q:ℚ)*S.b + (w.r:ℚ)*S.c ≤ 2 at t₂
      linarith [mul_nonneg (Nat.cast_nonneg w.q) (S.positive.le.trans S.ab),
        mul_nonneg (Nat.cast_nonneg w.r) ((S.positive.le.trans S.ab).trans S.bc)]
    have dn : v.rankDet w ≠ 0 := by
      have ne₁ : ((v.p:ℚ)-v.r)≠0 := sub_ne_zero.mpr (by exact_mod_cast pr.ne)
      have ne₂ : ((w.q:ℚ)-w.r)≠0 := sub_ne_zero.mpr (by exact_mod_cast qr.ne)
      unfold Counts.rankDet
      rw [show v.q=v.r from eq,sub_self,zero_mul,sub_zero]
      exact mul_ne_zero ne₁ ne₂
    simp only [equalRows,equalRowsAt,List.mem_flatMap,List.mem_range]
    refine ⟨v.r,by omega,v.p,pr,S.t i,S.weight i hi,?_⟩
    rw [if_pos tr,ea]
    simp only [List.mem_flatMap,List.mem_range]
    refine ⟨w.r,by omega,w.q,qr,w.p,by omega,S.t j,S.weight j hj,?_⟩
    rw [show (⟨v.p,v.r,v.r⟩ : Counts)=v from (congrArg (fun z => (⟨v.p,z,v.r⟩ : Counts)) (show v.q=v.r from eq).symm).trans (counts_eta v),
      counts_eta w]
    exact emits S i j dn
  · right
    let v := S.v i; let w := S.v j
    obtain ⟨_,r₁,_⟩ := S.third_bound hn i hi
    obtain ⟨_,r₂,q₂⟩ := S.third_bound hn j hj
    change v.r ≤ 6 at r₁
    change w.r ≤ 6 at r₂
    change w.q ≤ 2*max n 6 at q₂
    let h := v.r-v.q
    let H := w.q-w.r
    let m := v.r*H+w.r*h
    have hp : 0 < h := Nat.sub_pos_of_lt lo
    have Hp : 0 < H := Nat.sub_pos_of_lt up
    have hrat : (h:ℚ) = (v.r:ℚ)-v.q := Nat.cast_sub lo.le
    have Hrat : (H:ℚ) = (w.q:ℚ)-w.r := Nat.cast_sub up.le
    have mass : v.p*H + w.p*h < m := by
      unfold Counts.rankDet at det
      dsimp only [m]
      apply (Nat.cast_lt (α := ℚ)).mp
      push_cast
      rw [Hrat,hrat]
      change ((v.p:ℚ)-v.r)*((w.q:ℚ)-w.r)-((v.q:ℚ)-v.r)*((w.p:ℚ)-w.r) < 0 at det
      nlinarith only [det]
    have pbound : v.p ≤ m/H := (Nat.le_div_iff_mul_le Hp).2 (by omega)
    have Pbound : w.p ≤ (m-v.p*H)/h := (Nat.le_div_iff_mul_le hp).2 (by omega)
    simp only [oppositeRows,oppositeRowsAt,List.mem_flatMap,List.mem_range]
    refine ⟨w.q,by omega,v.r,by omega,v.q,lo,w.r,by omega,?_⟩
    rw [if_pos up]
    have gap : (S.t j-w.r)*h < ((v.r:ℚ)-S.t i)*H := by
      rw [hrat,Hrat]
      have bad := mul_lt_mul_of_pos_right det S.positive
      unfold Counts.rankDet at bad
      unfold System.t
      dsimp only [v,w] at *
      linear_combination bad + (((S.v j).q:ℚ)-(S.v j).r)*(S.v i).r*S.sum +
        (((S.v i).r:ℚ)-(S.v i).q)*(S.v j).r*S.sum
    change _ ∈ (targets n).flatMap _
    simp only [List.mem_flatMap]
    refine ⟨S.t i,S.weight i hi,S.t j,S.weight j hj,?_⟩
    rw [if_pos gap]
    change _ ∈ (List.range (m/H+1)).flatMap _
    simp only [List.mem_flatMap,List.mem_range]
    refine ⟨v.p,Nat.lt_succ_of_le pbound,w.p,?_,?_⟩
    · exact Nat.lt_succ_of_le Pbound
    rw [if_pos mass]
    rw [counts_eta v,counts_eta w]
    exact emits S i j det.ne

private def otherKeys : List Key :=
  [⟨7,8,15,19,42⟩,⟨15,8,9,13,30⟩,⟨21,11,12,19,42⟩,⟨12,1,1,2,4⟩,⟨12,1,2,5,8⟩]

instance (k : Key) : Decidable (CanonicalQ k) := by unfold CanonicalQ; infer_instance
instance (k : Key) : Decidable (TipShape k) := by unfold TipShape; infer_instance

private def checkedKey (k : Key) : Bool :=
  !areaSignTest k || decide (CanonicalQ k ∨ TipShape k ∨
      k ∈ records.map Record.key ∨ k ∈ extraAreaKeys ∨ k ∈ otherKeys)

private def checked (n : ℕ) : Bool := (candidates n).all checkedKey

private theorem checked_of_parts (n : ℕ)
    (equal : ∀ r < 7, (equalRowsAt n r).all checkedKey = true)
    (opposite : ∀ q < 2*max n 6+1, (oppositeRowsAt n q).all checkedKey = true) :
    checked n = true := by
  simpa only [checked,candidates,equalRows,oppositeRows,List.all_append,List.all_flatMap,
    Bool.and_eq_true_iff,List.all_eq_true,List.mem_range] using And.intro equal opposite


section
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem checked_5 : checked 5 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_7 : checked 7 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_8 : checked 8 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_9 : checked 9 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_10 : checked 10 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_11 : checked 11 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_12 : checked 12 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_13 : checked 13 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_14 : checked 14 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_15 : checked 15 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_16 : checked 16 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_17 : checked 17 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_18 : checked 18 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_19 : checked 19 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_20 : checked 20 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_21 : checked 21 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_22 : checked 22 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_23 : checked 23 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_24 : checked 24 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_30 : checked 30 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
private theorem checked_42 : checked 42 = true := by
  apply checked_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel
end

private theorem all_checked (n : ℕ) (hf : n ∈ finiteOrders) : checked n=true := by
  simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_5
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_30
  · exact checked_42

def rowScore (v : Counts) : ℤ := -4*(v.p:ℤ)+3*v.q+v.r

def boundedProfiles (k : Key) : List Counts :=
  profiles (2*k.denominator/k.a) (2*k.denominator/k.b) (2*k.denominator/k.c)

def cornerProfiles (k : Key) := (boundedProfiles k).filter fun v =>
  decide (v.weight k=cornerAngle k.sides)

def noncornerProfiles (k : Key) := (boundedProfiles k).filter fun v =>
  decide (v.weight k=1 ∨ v.weight k=2)

def balanceObstruction (k : Key) : Bool :=
  (cornerProfiles k).isEmpty ||
    ((cornerProfiles k).all (fun v => decide (0 < rowScore v)) &&
      (noncornerProfiles k).all (fun v => decide (0 ≤ rowScore v)))

private theorem other_checked : otherKeys.all balanceObstruction=true := by decide +kernel

private theorem inBounds {k : Key} {v : Counts}
    (ha : 0 < k.a) (hb : 0 < k.b) (hc : 0 < k.c) (hd : 0 < k.denominator)
    (h : v.weight k ≤ 2) : v∈boundedProfiles k := by
  unfold Counts.weight at h
  have D : (0:ℚ) < k.denominator := by exact_mod_cast hd
  have bound : v.p*k.a+v.q*k.b+v.r*k.c ≤ 2*k.denominator := by
    exact_mod_cast (div_le_iff₀ D).mp h
  apply in_profiles
  · exact (Nat.le_div_iff_mul_le ha).mpr (by omega)
  · exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
  · exact (Nat.le_div_iff_mul_le hc).mpr (by omega)

set_option maxHeartbeats 2000000 in
private theorem obstruction_impossible (k : Key) (d : LabelledDissection k)
    (hn : AllowedOrder k.sides) (key : keydata k) (bad : balanceObstruction k=true) : False := by
  classical
  obtain ⟨corn,non⟩ := labelled_vertex_weights k d hn.1
  let M := tilingVertices k.sides d.pieces
  let v := vertexCounts d.pieces
  let C := polygonCorners k.sides
  have subset : C ⊆ M := Finset.subset_union_left
  let x := Fan.vertex k.sides 0
  have nx : 0 < k.sides := lt_of_lt_of_le (by decide : 0 < 3) hn.1
  have xc : x∈C := Finset.mem_image_of_mem (fun i : Fin k.sides => Fan.vertex k.sides i.val)
    (Finset.mem_univ (⟨0,nx⟩ : Fin k.sides))
  have hd : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
  have δ : cornerAngle k.sides ≤ 2 := by
    unfold cornerAngle
    linarith [div_nonneg (show (0:ℚ) ≤ 2 by norm_num) (Nat.cast_nonneg k.sides : (0:ℚ) ≤ _)]
  have bounds (u : Counts) (h : u.weight k ≤ 2) := inBounds key.1 (key.1.trans_le key.2.1)
    ((key.1.trans_le key.2.1).trans_le key.2.2.1) hd h
  have cmem (i : Point) (h : i∈C) : v i∈cornerProfiles k := by
    have e := (corn i h).2
    exact List.mem_filter.mpr ⟨bounds _ (e.le.trans δ),decide_eq_true e⟩
  have omem (i : Point) (h : i∈M) (hc : i∉C) : v i∈noncornerProfiles k := by
    have e := non i h hc
    exact List.mem_filter.mpr ⟨bounds _ (by rcases e with e|e <;> rw [e] <;> norm_num),decide_eq_true e⟩
  have notempty : (cornerProfiles k).isEmpty=false := by
    cases h : cornerProfiles k with
    | nil => have hm := cmem x xc; simp [h] at hm
    | cons => rfl
  simp only [balanceObstruction,notempty,Bool.false_or,Bool.and_eq_true_iff] at bad
  have strict (i : Point) (h : i∈C) : 0 < rowScore (v i) :=
    of_decide_eq_true (List.all_eq_true.mp bad.1 _ (cmem i h))
  have good (i : Point) (h : i∈M) : 0 ≤ rowScore (v i) := by
    by_cases ci : i∈C
    · exact (strict i ci).le
    · exact of_decide_eq_true (List.all_eq_true.mp bad.2 _ (omem i h ci))
  have pos := Finset.sum_lt_sum (f := fun _ : Point => (0:ℤ)) good ⟨x,subset xc,strict x xc⟩
  have p : (∑ i∈M,((v i).p:ℤ))=d.count := by exact_mod_cast (total_vertex_counts k.sides d.pieces).1
  have q : (∑ i∈M,((v i).q:ℤ))=d.count := by exact_mod_cast (total_vertex_counts k.sides d.pieces).2.1
  have r : (∑ i∈M,((v i).r:ℤ))=d.count := by exact_mod_cast (total_vertex_counts k.sides d.pieces).2.2
  simp only [Finset.sum_const_zero,rowScore,Finset.sum_add_distrib,← Finset.mul_sum,p,q,r] at pos
  omega

/-- Start at the largest index. A failing low positive index gives an
equally early failure at the complementary index, without creating a list
of all units or allocating a list of length equal to the full period. -/
def checkSigns (k : Key) : ℕ → Bool
  | 0 => true
  | j+1 => decide (Nat.Coprime j (Area.order k) → 0 ≤ signProduct k j) && checkSigns k j

private theorem signs_iff (k : Key) (m : ℕ) :
    checkSigns k m=true ↔ ∀ j < m, Nat.Coprime j (Area.order k) → 0 ≤ signProduct k j := by
  induction m with
  | zero => simp [checkSigns]
  | succ m ih =>
    simp only [checkSigns,Bool.and_eq_true_iff,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨last,rest⟩ j hj
      by_cases eq : j=m
      · subst j; exact last
      · exact rest j (by omega)
    · intro all
      exact ⟨all m (by omega),fun j hj => all j (by omega)⟩

private theorem signs_from_area (k : Key) (h : areaSignTest k=true) :
    checkSigns k (Area.order k)=true := by
  apply (signs_iff _ _).2
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hj))

def orderKey (k : Key) : Bool :=
  !checkSigns k (Area.order k) || (decide (CanonicalQ k ∨ TipShape k ∨
    k∈records.map Record.key ∨ k∈extraAreaKeys ∨ k∈largeAreaKeys) || balanceObstruction k)

/-- A finite arithmetic test for a specified order. Every operand is computed
from integer counts and rational angle keys. The supplied obstruction tables
and a separating linear form account for noncanonical keys. -/
def orderTest (n : ℕ) : Bool := (candidates n).all orderKey

theorem orderTest_of_parts (n : ℕ)
    (equal : ∀ r < 7, (equalRowsAt n r).all orderKey = true)
    (opposite : ∀ q < 2*max n 6+1, (oppositeRowsAt n q).all orderKey = true) :
    orderTest n = true := by
  simpa only [orderTest,candidates,equalRows,oppositeRows,List.all_append,List.all_flatMap,
    Bool.and_eq_true_iff,List.all_eq_true,List.mem_range] using And.intro equal opposite

theorem order_test_at_finite {n : ℕ} (finite : n∈finiteOrders) : orderTest n=true := by
  apply List.all_eq_true.mpr
  intro k hk
  unfold orderKey
  have hAll : (candidates n).all checkedKey = true := all_checked n finite
  have h := List.all_eq_true.mp hAll k hk
  unfold checkedKey at h
  by_cases sig : checkSigns k (Area.order k)=true
  · have area : areaSignTest k=true := by
      apply List.all_eq_true.mpr
      intro j hj
      exact decide_eq_true ((signs_iff k _).1 sig j (List.mem_range.mp hj))
    simp only [area,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
    simp only [sig,Bool.not_true,Bool.false_or]
    rcases h with c|t|o|e|b
    · simp [c]
    · simp [t]
    · simp [o]
    · simp [e]
    · simp [List.all_eq_true.mp other_checked k b]
  · have off : checkSigns k (Area.order k)=false := by cases eq : checkSigns k (Area.order k) <;> simp_all
    simp [off]

/-- A passing order test certifies the exhaustive angle list for any actual
irregular dissection, independently of the order or the tile count. -/
theorem alternatives_of_order_test (k : Key) (d : LabelledDissection k) (hn : AllowedOrder k.sides)
    (checked : orderTest k.sides=true)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator ∧ pack k.sides k.qa k.qb k.qc=k)
    (irr : d.irregular) :
    CanonicalQ k ∨ TipShape k ∨ k∈records.map Record.key ∨ k∈extraAreaKeys ∨ k∈largeAreaKeys := by
  let data : keydata k := ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1⟩
  let S := asSystem k d hn data irr
  have mem := S.candidate hn.1
  change pack k.sides k.qa k.qb k.qc ∈ candidates k.sides at mem
  rw [key.2.2.2.2] at mem
  have test := List.all_eq_true.mp checked k mem
  unfold orderKey at test
  rw [signs_from_area k (actual_area_sign k d hn.1 data)] at test
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,decide_eq_true_eq] at test
  exact test.resolve_right (obstruction_impossible k d hn data)

-- The finite catalogue for actual irregular dissections allows arbitrary corner multiplicities.
theorem alternatives (k : Key) (d : LabelledDissection k) (hn : AllowedOrder k.sides)
    (finite : k.sides∈finiteOrders)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator ∧ pack k.sides k.qa k.qb k.qc=k)
    (irr : d.irregular) :
    CanonicalQ k ∨ TipShape k ∨ k∈records.map Record.key ∨ k∈extraAreaKeys := by
  rcases alternatives_of_order_test k d hn (order_test_at_finite finite) key irr with c|t|o|x|l
  · exact Or.inl c
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl o))
  · exact Or.inr (Or.inr (Or.inr x))
  · have disjoint : largeAreaKeys.all (fun e => decide (e.sides∉finiteOrders)) = true := by decide
    exact (of_decide_eq_true (List.all_eq_true.mp disjoint k l) finite).elim

end
end RegularPolygonTiling.CapFree
