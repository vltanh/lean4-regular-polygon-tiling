module

public import RegularPolygonTiling.AngleSearch

@[expose] public section
namespace RegularPolygonTiling

namespace CornerArithmetic

/-- A repeated angle at a corner containing at least three angles accounts
for strictly less than half of every conjugate corner angle. -/
private def Small (N d a : ℕ) : Prop :=
  ∀ j, j.Coprime d → 2*(j%N) < N → 2*N*((j*a)%d) < d*(N-2*(j%N))

def OrderTest (n : ℕ) : Prop :=
  0 < n ∧ (∃ e : Fin n, e.val.Coprime n ∧ 2*e.val < n ∧ 3*(n-2*e.val) ≤ 2*n) ∧
  ∀ a : Fin (2*n), 0 < a.val → ∃ j : Fin (2*n), j.val.Coprime (2*n) ∧
    2*(j.val%n) < n ∧ n-2*(j.val%n) ≤ (j.val*a.val)%(2*n)

private instance (n : ℕ) : Decidable (OrderTest n) := by unfold OrderTest; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem orderTest {n : ℕ} (h : n ∈ finiteOrders) : OrderTest n := by
  simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide

theorem lift_unit {m d j : ℕ} (hd : 0 < d) (hm : m∣d) (hj : j.Coprime m) :
    ∃ k, k.Coprime d ∧ k ≡ j [MOD m] := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hm (ZMod.unitOfCoprime j hj)
  refine ⟨u.val.val,ZMod.val_coe_unit_coprime u,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  calc
    (u.val.val : ZMod m) = ↑(ZMod.unitsMap hm u) := by rw [ZMod.unitsMap_val,ZMod.natCast_val]
    _ = (j : ZMod m) := by rw [hu] <;> rfl

private theorem reduce_small {N d a p : ℕ} (hp : 0 < p) (hd : 0 < d) (hn : N∣d)
    (sm : Small N (d*p) (a*p)) : Small N d a := by
  intro j hj bound
  obtain ⟨k,hk,eq⟩ := lift_unit (Nat.mul_pos hd hp) (dvd_mul_right d p) hj
  have same : k%N=j%N := eq.of_dvd hn
  have e := sm k hk (by rwa [same])
  rw [same,← Nat.mul_assoc,Nat.mul_mod_mul_right,show (k*a)%d=(j*a)%d from eq.mul_right a] at e
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  calc
    (2*N*((j*a)%d))*p = 2*N*(((j*a)%d)*p) := by ring
    _ < (d*p)*(N-2*(j%N)) := e
    _ = _ := by ring

/-- The upper digit of (u+s*t)*a modulo s*p runs through all residues
modulo p provided p does not divide a. The lower digit is fixed. -/
theorem digit_lift {s p u a : ℕ} (hs : 0 < s) (hp : p.Prime) (ha : ¬p∣a)
    (l : ℕ) (hl : l < p) :
    ∃ t, ((u+s*t)*a)%(s*p) = (u*a)%s+s*l := by
  letI : Fact p.Prime := ⟨hp⟩
  let h := (u*a)/s
  let t : ZMod p := ((l : ZMod p)-(h : ZMod p)) / (a : ZMod p)
  have nz : (a : ZMod p) ≠ 0 := fun e => ha ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have eq : h+t.val*a ≡ l [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [t]
    rw [div_mul_cancel₀ _ nz]
    abel
  have decomp : (u+s*t.val)*a = (u*a)%s+s*(h+t.val*a) := by
    have e := Nat.mod_add_div (u*a) s
    dsimp [h]
    nlinarith only [e]
  have rbound : (u*a)%s+s*l < s*p := by
    have le := Nat.mul_le_mul_left s (show l+1 ≤ p by omega)
    nlinarith only [Nat.mod_lt (u*a) hs,le]
  refine ⟨t.val,?_⟩
  rw [decomp]
  have e := (eq.mul_left' s).add_left ((u*a)%s)
  exact (show (_ % (s*p)) = ((u*a)%s+s*l)%(s*p) from e).trans (Nat.mod_eq_of_lt rbound)

private theorem prime_step {N s p a : ℕ} (T : OrderTest N) (hn : 2*N ∣ s)
    (hs : 0 < s) (hp : p.Prime) (sm : Small N (s*p) a) : p∣a := by
  by_contra ha
  obtain ⟨e,ce,half,short⟩ := T.2.1
  have n_s : N∣s := dvd_trans (dvd_mul_left N 2) hn
  obtain ⟨u,cu,ue⟩ := lift_unit hs n_s ce
  have high (l : ℕ) (hl : l < p) (big : p ≤ 3*l) :
      p∣(u*a)%s+s*l ∧ ¬p∣s := by
    obtain ⟨t,eq⟩ := digit_lift hs hp ha l hl
    let j := u+s*t
    have js : j.Coprime s := (Nat.coprime_add_mul_left_left _ _ _).mpr cu
    have je : j%N=e.val := by
      have h : j ≡ u [MOD s] := by simp [j,Nat.ModEq]
      have eqn : j%N=e.val%N := (h.of_dvd n_s).trans ue
      exact eqn.trans (Nat.mod_eq_of_lt e.isLt)
    have jp : p∣j := by
      by_contra notDvd
      have cop : j.Coprime (s*p) := js.mul_right ((hp.coprime_iff_not_dvd.mpr notDvd).symm)
      have wrong := sm j cop (by rwa [je])
      rw [je,show (j*a)%(s*p)=(u*a)%s+s*l from eq] at wrong
      have first := Nat.mul_le_mul_left s big
      have second := Nat.mul_le_mul_left (s*p) short
      have third := Nat.mul_le_mul_left (2*N) first
      nlinarith only [wrong,second,third,Nat.zero_le (2*N*((u*a)%s))]
    have dv : p∣(j*a)%(s*p) :=
      (Nat.dvd_mod_iff (dvd_mul_left p s)).mpr (dvd_mul_of_dvd_left jp _)
    rw [show (j*a)%(s*p)=(u*a)%s+s*l from eq] at dv
    exact ⟨dv,fun ps => Nat.not_coprime_of_dvd_of_dvd hp.one_lt jp ps js⟩
  have pp := hp.two_le
  have top := high (p-1) (by omega) (by omega)
  by_cases two : p=2
  · subst p
    exact top.2 (dvd_trans (dvd_mul_right 2 N) hn)
  · have next := high (p-2) (by omega) (by omega)
    have eq : (u*a)%s+s*(p-1) = (u*a)%s+s*(p-2) + s := by
      rw [show p-1 = (p-2)+1 by omega,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    rw [eq] at top
    exact next.2 ((Nat.dvd_add_right next.1).mp top.1)

private theorem no_small_multiple {N : ℕ} (T : OrderTest N) (k : ℕ) (hk : 0 < k)
    (a : ℕ) (lo : 0 < a) (hi : a < (2*N)*k) : ¬Small N ((2*N)*k) a := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    intro sm
    by_cases one : k=1
    · subst k
      simp only [Nat.mul_one] at sm hi
      obtain ⟨j,cj,half,large⟩ := T.2.2 ⟨a,hi⟩ lo
      have w := sm j.val cj half
      exact (not_lt_of_ge (Nat.mul_le_mul_left (2*N) large)) w
    · obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
      obtain ⟨l,hl⟩ := pd
      have e : k=l*p := hl.trans (Nat.mul_comm p l)
      have lp : 0 < l := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at e; omega
      let s := (2*N)*l
      have sp : 0 < s := Nat.mul_pos (Nat.mul_pos (by decide) T.1) lp
      have factor : (2*N)*k=s*p := by rw [e]; dsimp [s]; ring
      rw [factor] at sm hi
      have da := prime_step T (show 2*N∣s from dvd_mul_right _ _) sp hp sm
      obtain ⟨b,eb⟩ := da
      have ab : a=b*p := eb.trans (Nat.mul_comm _ _)
      rw [ab] at sm hi lo
      have lt : l < k := by rw [e]; nlinarith [Nat.mul_lt_mul_of_pos_left hp.one_lt lp]
      have n_s : N∣s := dvd_trans (dvd_mul_left N 2) (dvd_mul_right (2*N) l)
      exact ih l lt lp b (by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at lo)
        (Nat.lt_of_mul_lt_mul_right hi) (reduce_small hp.pos sp n_s sm)

private theorem no_small {N d a : ℕ} (T : OrderTest N) (hd : 0 < d)
    (lo : 0 < a) (hi : a < d) : ¬Small N d a := by
  intro sm
  let z := 2*N
  have zp : 0 < z := Nat.mul_pos (by decide) T.1
  apply no_small_multiple T d hd (z*a) (Nat.mul_pos zp lo) (Nat.mul_lt_mul_of_pos_left hi zp)
  intro j cop h
  have e := sm j (cop.of_dvd_right (dvd_mul_left d z)) h
  change 2*N*((j*(z*a))%(z*d)) < (z*d)*(N-2*(j%N))
  rw [show j*(z*a)=z*(j*a) by ring,Nat.mul_mod_mul_left]
  calc
    2*N*(z*((j*a)%d)) = z*(2*N*((j*a)%d)) := by ring
    _ < z*(d*(N-2*(j%N))) := Nat.mul_lt_mul_of_pos_left e zp
    _ = _ := by ring

private theorem repeated_strict {p q r x y z : ℕ} (hp : 2 ≤ p) (many : 2 < p+q+r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 2*x < p*x+q*y+r*z := by
  by_cases large : 2 < p
  · have := Nat.mul_lt_mul_of_pos_right large hx
    omega
  · have eq : p=2 := by omega
    subst p
    rcases (show 0 < q ∨ 0 < r by omega) with h|h
    · have := Nat.mul_pos h hy
      omega
    · have := Nat.mul_pos h hz
      omega

/-- The Galois equations alone give the two-angle corner bound at every
order in the finite search. No restriction on the input angular denominator
is used. -/
theorem cap_with_test (k : Key) (v : Counts) (T : OrderTest k.sides) (large : 2 < k.sides)
    (ha : 0 < k.a) (hb : 0 < k.b) (hc : 0 < k.c)
    (sum : k.a+k.b+k.c=k.denominator) (gal : GaloisCorner k v) : v.p+v.q+v.r ≤ 2 := by
  let N := k.sides
  let d := Nat.lcm N k.denominator
  let f := d/k.denominator
  let A := k.a*f
  let B := k.b*f
  let C := k.c*f
  have n3 : 2 < N := large
  have den : 0 < k.denominator := by omega
  have dp : 0 < d := Nat.lcm_pos (by omega) den
  have nd : N∣d := Nat.dvd_lcm_left _ _
  have fd : k.denominator∣d := Nat.dvd_lcm_right _ _
  have prod : f*k.denominator=d := Nat.div_mul_cancel fd
  have fp : 0 < f := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at prod
    omega
  have all : A+B+C=d := by
    dsimp [A,B,C]
    rw [← Nat.add_mul,← Nat.add_mul,sum,Nat.mul_comm,prod]
  have posA : 0 < A := Nat.mul_pos ha fp
  have posB : 0 < B := Nat.mul_pos hb fp
  have posC : 0 < C := Nat.mul_pos hc fp
  let R (j a : ℕ) := (j*a)%d
  have spec (j : ℕ) (cop : j.Coprime d) (half : 2*(j%N) < N) :
      R j A+R j B+R j C=d ∧
        N*(v.p*R j A+v.q*R j B+v.r*R j C)=d*(N-2*(j%N)) := by
    let jj : Fin d := ⟨j%d,Nat.mod_lt _ dp⟩
    have jc : jj.val.Coprime d := (ZMod.coprime_mod_iff_coprime _ _).mpr cop
    have modn : jj.val%N=j%N := (Nat.mod_modEq j d).of_dvd nd
    have e := gal jj jc (by change 2*(jj.val%N) < N; rwa [modn])
    change ((jj.val*k.a*f)%d)+((jj.val*k.b*f)%d)+((jj.val*k.c*f)%d)=d ∧
      N*(v.p*((jj.val*k.a*f)%d)+v.q*((jj.val*k.b*f)%d)+v.r*((jj.val*k.c*f)%d))
        = d*(N-2*(jj.val%N)) at e
    have reduce (a : ℕ) : (jj.val*a*f)%d = R j (a*f) := by
      rw [Nat.mul_assoc]
      exact (Nat.mod_modEq j d).mul_right _
    simpa only [reduce,modn,A,B,C] using e
  have posR {j a : ℕ} (cp : j.Coprime d) (lo : 0 < a) (hi : a < d) : 0 < R j a := by
    by_contra! h
    have dv : d∣j*a := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero h)
    exact (not_le_of_gt hi) (Nat.le_of_dvd lo (cp.symm.dvd_of_dvd_mul_left dv))
  by_contra! many
  have rep : 2 ≤ v.p ∨ 2 ≤ v.q ∨ 2 ≤ v.r := by
    by_contra! no
    have ⟨p,q,r⟩ : v.p=1 ∧ v.q=1 ∧ v.r=1 := by omega
    have one : 1%N=1 := Nat.mod_eq_of_lt (by omega)
    obtain ⟨s,w⟩ := spec 1 (Nat.coprime_one_left _) (by rw [one] <;> omega)
    rw [p,q,r,Nat.one_mul,Nat.one_mul,Nat.one_mul,s,one] at w
    have less := Nat.mul_lt_mul_of_pos_left (show N-2 < N by omega) dp
    nlinarith only [w,less]
  have handle (a : ℕ) (lo : 0 < a) (hi : a < d)
      (strict : ∀ j, j.Coprime d → 2*R j a < v.p*R j A+v.q*R j B+v.r*R j C) : False := by
    apply no_small T dp lo hi
    intro j cp half
    obtain ⟨_,e⟩ := spec j cp half
    calc
      2*N*((j*a)%d) = N*(2*R j a) := by dsimp [R]; ring
      _ < N*(v.p*R j A+v.q*R j B+v.r*R j C) := Nat.mul_lt_mul_of_pos_left (strict j cp) T.1
      _ = _ := e
  rcases rep with p|q|r
  · apply handle A posA (by omega)
    intro j cp
    exact repeated_strict p many (posR cp posA (by omega)) (posR cp posB (by omega))
      (posR cp posC (by omega))
  · apply handle B posB (by omega)
    intro j cp
    have eq := repeated_strict q (show 2 < v.q+v.p+v.r by omega)
      (posR cp posB (by omega)) (posR cp posA (by omega)) (posR cp posC (by omega))
    simpa only [Nat.add_comm (v.q*R j B) (v.p*R j A)] using eq
  · apply handle C posC (by omega)
    intro j cp
    have eq := repeated_strict r (show 2 < v.r+v.p+v.q by omega)
      (posR cp posC (by omega)) (posR cp posA (by omega)) (posR cp posB (by omega))
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eq

theorem cap (k : Key) (v : Counts) (order : k.sides ∈ finiteOrders)
    (ha : 0 < k.a) (hb : 0 < k.b) (hc : 0 < k.c)
    (sum : k.a+k.b+k.c=k.denominator) (gal : GaloisCorner k v) : v.p+v.q+v.r ≤ 2 := by
  apply cap_with_test k v (orderTest order) _ ha hb hc sum gal
  simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at order
  omega

end CornerArithmetic

theorem corner_cap_of_galois (k : Key) (v : Counts) (order : k.sides ∈ finiteOrders)
    (ha : 0 < k.a) (hb : 0 < k.b) (hc : 0 < k.c)
    (total : k.a+k.b+k.c=k.denominator) (gal : GaloisCorner k v) : v.p+v.q+v.r ≤ 2 :=
  CornerArithmetic.cap k v order ha hb hc total gal

end RegularPolygonTiling
