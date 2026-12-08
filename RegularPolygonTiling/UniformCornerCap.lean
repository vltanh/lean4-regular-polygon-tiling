module

public import RegularPolygonTiling.CornerCap

@[expose] public section
namespace RegularPolygonTiling.CornerArithmetic

private theorem gap_unit {n e b : ℕ} (eq : n=2*e+b) (base : e.Coprime b) : e.Coprime n := by
  rw [eq,Nat.add_comm,Nat.coprime_add_mul_right_right]
  exact base

private theorem nonzero_residue {m e a : ℕ} (cp : e.Coprime m) (ap : 0 < a) (am : a < m) :
    0 < (e*a)%m := by
  by_contra! z
  have d : m∣e*a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact (not_le_of_gt am) (Nat.le_of_dvd ap (cp.symm.dvd_of_dvd_mul_left d))

/-- For n=2e+4, the residue 2 at the unit e becomes at least 8 at
e-2. Doubling the second residue gives 8 modulo 2n. The smaller solution
would make the even n divide the odd integer a+1. -/
private theorem offset_two {n e a : ℕ} (ng : 421 ≤ n) (eq : n=2*e+4)
    (eo : e%2=1) (hr : (e*a)%(2*n)=2) : 8 ≤ ((e-2)*a)%(2*n) := by
  let m := 2*n
  let r := ((e-2)*a)%m
  have eqr : e*a ≡ 2 [MOD m] := hr.trans (Nat.mod_eq_of_lt (by dsimp [m]; omega)).symm
  have da : 2∣a := by
    have ev : 2∣e*a := (eqr.dvd_iff (show 2∣m from dvd_mul_right 2 n)).mpr (dvd_refl 2)
    exact (Nat.prime_two.dvd_mul.mp ev).resolve_left (by omega)
  obtain ⟨t,atw⟩ := da
  have na : n*a ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr ⟨t,by dsimp [m]; rw [atw]; ring⟩
  have four : 4+4*a ≡ 0 [MOD m] := by
    calc
      4+4*a ≡ 2*(e*a)+4*a [MOD m] := (eqr.symm.mul_left 2).add_right _
      _ = n*a := by rw [eq]; ring
      _ ≡ 0 [MOD m] := na
  have ir : r+2*a ≡ 2 [MOD m] := by
    calc
      r+2*a ≡ (e-2)*a+2*a [MOD m] := (Nat.mod_modEq _ _).add_right _
      _ = e*a := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2 ≤ e)]
      _ ≡ 2 [MOD m] := eqr
  have dbl : 2*r ≡ 2*4 [MOD 2*n] := by
    apply Nat.ModEq.add_right_cancel' (4*a)
    calc
      2*r+4*a = 2*(r+2*a) := by ring
      _ ≡ 4 [MOD m] := ir.mul_left 2
      _ ≡ 4+(4+4*a) [MOD m] := four.symm.add_left 4
      _ = 2*4+4*a := by ring
  have red : r ≡ 4 [MOD n] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) dbl
  by_contra! small
  change r < 8 at small
  have rf : r=4 := by
    change r%n=4%n at red
    rwa [Nat.mod_eq_of_lt (by omega : r < n),Nat.mod_eq_of_lt (by omega : 4 < n)] at red
  rw [rf] at ir
  have cancel : 2*(a+1) ≡ 2*0 [MOD 2*n] := by
    apply Nat.ModEq.add_right_cancel' 2
    simpa only [show 2*(a+1)+2=4+2*a by ring] using ir
  have div := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.mul_left_cancel' (by decide : 2≠0) cancel)
  have impossible := dvd_trans (show 2∣n from ⟨e+2,by omega⟩) div
  omega

/-- A constant number of explicitly chosen units suffices for the corner
multiplicity test at all orders above 420. -/
theorem order_test_above_420 (n : ℕ) (large : 421 ≤ n) : OrderTest n := by
  let e := if n%2=1 then n/2 else if n%4=0 then n/2-1 else n/2-2
  let g := n-2*e
  have forms : (n%2=1 ∧ g=1) ∨ (n%2=0 ∧ e%2=1 ∧ (g=2 ∨ g=4)) := by
    dsimp [e,g]
    split
    · left; omega
    · right; split <;> omega
  have gb : 0 < g ∧ g ≤ 4 := by rcases forms with h|⟨_,_,h|h⟩ <;> omega
  have en : n=2*e+g := by dsimp [e,g]; split <;> (try split) <;> omega
  have cp : e.Coprime n := by
    apply gap_unit en
    rcases forms with ⟨_,h⟩|⟨_,odd,h|h⟩
    · simp [h]
    · rw [h]; exact Nat.coprime_two_right.mpr (by exact ⟨e/2,by omega⟩)
    · rw [h]
      have c : e.Coprime 2 := Nat.coprime_two_right.mpr ⟨e/2,by omega⟩
      exact c.mul_right c
  have ep : e < n := by omega
  refine ⟨by omega,⟨⟨e,ep⟩,cp,by change 2*e < n; omega,by change 3*g ≤ 2*n; omega⟩,?_⟩
  intro a ap
  let m := 2*n
  have mp : 0 < m := by dsimp [m]; omega
  have am : a.val < m := a.isLt
  have nm : n∣m := dvd_mul_left _ _
  have give (j : ℕ) (cj : j.Coprime m) (half : 2*(j%n) < n)
      (mark : n-2*(j%n) ≤ (j*a.val)%m) :
      ∃ j : Fin (2*n), j.val.Coprime (2*n) ∧ 2*(j.val%n) < n ∧
        n-2*(j.val%n) ≤ (j.val*a.val)%(2*n) := by
    let J : Fin m := ⟨j%m,Nat.mod_lt _ mp⟩
    have ne : J.val%n=j%n := (Nat.mod_modEq j m).of_dvd nm
    have re : (J.val*a.val)%m=(j*a.val)%m := (Nat.mod_modEq j m).mul_right _
    exact ⟨J,(ZMod.coprime_mod_iff_coprime _ _).mpr cj,by rwa [ne],by rwa [ne,re]⟩
  rcases forms with ⟨_,one⟩|⟨ev,odd,hg⟩
  · obtain ⟨j,cj,jc⟩ := lift_unit mp nm cp
    have je : j%n=e := (show j%n=e%n from jc).trans (Nat.mod_eq_of_lt ep)
    apply give j cj (by rw [je]; omega)
    rw [je]
    change g ≤ _
    rw [one]
    exact nonzero_residue cj ap am
  have e2 : e.Coprime 2 := Nat.coprime_two_right.mpr ⟨e/2,by omega⟩
  have em : e.Coprime m := e2.mul_right cp
  let r := (e*a.val)%m
  have rp : 0 < r := nonzero_residue em ap am
  by_cases enough : g ≤ r
  · exact give e em (by rw [Nat.mod_eq_of_lt ep]; omega) (by rwa [Nat.mod_eq_of_lt ep])
  by_cases even : 2∣r
  · have four : g=4 := by rcases hg with h|h <;> omega
    have rr : r=2 := by omega
    let j := e-2
    have je : j < n := by dsimp [j]; omega
    have j2 : j.Coprime 2 := Nat.coprime_two_right.mpr ⟨j/2,by dsimp [j]; omega⟩
    have jn : j.Coprime n := gap_unit (show n=2*j+8 by dsimp [j]; omega)
      ((j2.mul_right j2).mul_right j2)
    apply give j (j2.mul_right jn) (by rw [Nat.mod_eq_of_lt je]; dsimp [j]; omega)
    rw [Nat.mod_eq_of_lt je,show n-2*j=8 by dsimp [j]; omega]
    exact offset_two large (by omega) odd rr
  have ao : ¬2∣a.val := by
    intro dv
    apply even
    exact (Nat.dvd_mod_iff (show 2∣m from dvd_mul_right 2 n)).mpr (dvd_mul_of_dvd_right dv e)
  have na : n*a.val ≡ n [MOD m] := by
    have eq : a.val=2*(a.val/2)+1 := by omega
    have mul : n*a.val=n+m*(a.val/2) := by dsimp [m]; nlinarith only [congrArg (fun t : ℕ => n*t) eq]
    simp [mul,Nat.ModEq]
  have big : ((e+n)*a.val)%m=r+n := by
    have z : (e+n)*a.val ≡ r+n [MOD m] := by
      rw [Nat.add_mul]
      exact (Nat.mod_modEq (e*a.val) m).symm.add na
    exact (show ((e+n)*a.val)%m=(r+n)%m from z).trans
      (Nat.mod_eq_of_lt (by dsimp [m]; omega))
  have q2 : (e+n).Coprime 2 := Nat.coprime_two_right.mpr ⟨(e+n)/2,by omega⟩
  have qn : (e+n).Coprime n := by simpa using cp
  apply give (e+n) (q2.mul_right qn)
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt ep]; omega
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt ep,big]; omega

theorem cap_above_420 (k : Key) (v : Counts) (large : 421 ≤ k.sides)
    (ha : 0 < k.a) (hb : 0 < k.b) (hc : 0 < k.c)
    (total : k.a+k.b+k.c=k.denominator) (gal : GaloisCorner k v) : v.p+v.q+v.r ≤ 2 :=
  cap_with_test k v (order_test_above_420 k.sides large) (by omega) ha hb hc total gal

end RegularPolygonTiling.CornerArithmetic
