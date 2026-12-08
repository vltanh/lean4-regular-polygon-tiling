module

public import RegularPolygonTiling.ResidueDescent

@[expose] public section
namespace RegularPolygonTiling.CornerArithmetic

private theorem coprime_at_offset (j n r : ℕ) (base : n.Coprime r)
    (eq : n=5*j+r ∨ n+r=5*j) : j.Coprime n := by
  let g := j.gcd n
  have gj : g∣j := Nat.gcd_dvd_left j n
  have gn : g∣n := Nat.gcd_dvd_right j n
  have gm : g∣5*j := dvd_mul_of_dvd_right gj 5
  have gr : g∣r := by
    rcases eq with eq|eq
    · exact (Nat.dvd_add_right gm).mp (eq ▸ gn)
    · exact (Nat.dvd_add_right gn).mp (eq.symm ▸ gm)
  have gu : g∣n.gcd r := Nat.dvd_gcd gn gr
  rw [show n.gcd r=1 from base] at gu
  exact Nat.dvd_one.mp gu

/-- There is a unit modulo every n ≥ 43 strictly between n/6 and n/4.
Most orders use the nearest integer to n/5. For multiples of six an integer
just above n/6 suffices. Only orders 43 through 50 require direct checks. -/
theorem interval_unit (n : ℕ) (hn : 43 ≤ n) :
    ∃ j : Fin n, n < 6*j.val ∧ 4*j.val < n ∧ j.val.Coprime n := by
  by_cases low : n ≤ 50
  · interval_cases n <;> decide
  have give (j : ℕ) (lo : n < 6*j) (hi : 4*j < n) (cp : j.Coprime n) :
      ∃ j : Fin n, n < 6*j.val ∧ 4*j.val < n ∧ j.val.Coprime n :=
    ⟨⟨j,by omega⟩,lo,hi,cp⟩
  by_cases six : 6∣n
  · obtain ⟨s,eq⟩ := six
    let v := if s%2=0 then (if s%3=2 then 3 else 1) else
      (if s%3=1 then 4 else 2)
    let j := s+v
    have js : j.Coprime s := by
      dsimp only [j,v]
      split
      · split
        · simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣s))
        · simp
      · have os : (2:ℕ).Coprime s := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        split
        · simpa using (os.mul_left os : (2*2).Coprime s)
        · simpa using os
    have j2 : j.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      dsimp [j,v]; split <;> split <;> omega : ¬2∣j)).symm
    have j3 : j.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by
      dsimp [j,v]; split <;> split <;> omega : ¬3∣j)).symm
    have cp : j.Coprime n := by rw [eq]; exact (j2.mul_right j3).mul_right js
    apply give j _ _ cp <;> dsimp [j,v] <;> split <;> split <;> omega
  by_cases five : 5∣n
  · obtain ⟨s,eq⟩ := five
    by_cases odd : s%5=4
    · let j := s-1
      have j5 : j.Coprime 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
        (by dsimp [j]; omega : ¬5∣j)).symm
      have js : j.Coprime s := by
        have fact : s=1+j*1 := by dsimp [j]; omega
        exact (congrArg (fun t : ℕ => j.Coprime t) fact).mpr (by simp)
      apply give j _ _ ((congrArg (fun z : ℕ => j.Coprime z) eq).mpr (j5.mul_right js)) <;> dsimp [j] <;> omega
    · let j := s+1
      have j5 : j.Coprime 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
        (by dsimp [j]; omega : ¬5∣j)).symm
      have js : j.Coprime s := by simp [j]
      apply give j _ _ ((congrArg (fun z : ℕ => j.Coprime z) eq).mpr (j5.mul_right js)) <;> dsimp [j] <;> omega
  let a := n/5
  have fifth : n=5*a+n%5 := by dsimp [a]; omega
  have rem : n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  have close (j r : ℕ) (base : n.Coprime r) (eq : n=5*j+r ∨ n+r=5*j)
      (small : r ≤ 3) := give j (by rcases eq with h|h <;> omega)
        (by rcases eq with h|h <;> omega) (coprime_at_offset j n r base eq)
  rcases rem with r|r|r|r
  · exact close a 1 (Nat.coprime_one_right _) (Or.inl (by omega)) (by decide)
  · by_cases ev : 2∣n
    · have q := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣n)).symm
      exact close (a+1) 3 q (Or.inr (by omega)) (by decide)
    · exact close a 2 (Nat.prime_two.coprime_iff_not_dvd.mpr ev).symm (Or.inl (by omega)) (by decide)
  · by_cases ev : 2∣n
    · have q := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣n)).symm
      exact close a 3 q (Or.inl (by omega)) (by decide)
    · exact close (a+1) 2 (Nat.prime_two.coprime_iff_not_dvd.mpr ev).symm (Or.inr (by omega)) (by decide)
  · exact close (a+1) 1 (Nat.coprime_one_right _) (Or.inr (by omega)) (by decide)


/-- The half-corner template with complementary angle 4π/n violates the
conjugated area identity at every order exceeding 42. -/
theorem four_over_order_impossible (k : Key) (d : LabelledDissection k) (hn : 43 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (u v w : ℕ) (labels : [u,v,w].Perm [k.a,k.b,k.c])
    (four : k.sides*u=4*k.denominator)
    (half : (2*k.sides)*v=k.denominator*(k.sides-2))
    (last : (2*k.sides)*w=k.denominator*(k.sides-6)) : False := by
  let n := k.sides
  let D := k.denominator
  let m := 2*n
  have np : 0 < n := by dsimp [n]; omega
  have dp : 0 < D := by obtain ⟨_,_,_,_⟩ := key; dsimp [D]; omega
  obtain ⟨g,lo,hi,cg⟩ := interval_unit n hn
  have mn : n∣m := dvd_mul_left _ _
  obtain ⟨j,unit,cong⟩ := lift_unit (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) np) dp)
    (mn.trans (dvd_mul_right m D)) cg
  have all : Area.order k∣m*D := Nat.lcm_dvd (mn.trans (dvd_mul_right m D))
    ⟨n,by dsimp [m,n,D]; ring⟩
  have jn : j%n=g.val := (show j%n=g.val%n from cong).trans (Nat.mod_eq_of_lt g.isLt)
  have sum := area_residue_sum k d (by omega) key j (unit.of_dvd_right all)
    (by change 2*(j%n) < n; rw [jn]; omega)
  have turn : j*n≡n [MOD m] := by
    have even : 2∣m*D := (dvd_mul_right 2 n).trans (dvd_mul_right m D)
    have two := unit.of_dvd_right even
    have odd : j%2=1 := by
      by_contra! bad
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (by omega : 2∣j) (dvd_refl 2) two
    have decomp : j=1+2*(j/2) := by omega
    have eq : j*n=n+m*(j/2) := by
      dsimp [m]; nlinarith only [congrArg (fun x : ℕ => x*n) decomp]
    simp [eq,Nat.ModEq]
  have times (t : ℕ) : j*(2*t) ≡ g.val*(2*t) [MOD m] := by
    simpa only [m,Nat.mul_comm j 2,Nat.mul_comm g.val 2,← Nat.mul_assoc] using
      ((cong.mul_left' 2).mul_right t)
  have sub (t z : ℕ) (bound : 2*t ≤ n) (valid : z < m)
      (eq : z+g.val*(2*t) ≡ n [MOD m]) : (j*(n-2*t))%m=z := by
    have mod : j*(n-2*t) ≡ z [MOD m] := Nat.ModEq.add_right_cancel (times t)
      (by rw [← Nat.mul_add,Nat.sub_add_cancel bound]; exact turn.trans eq.symm)
    exact (show (j*(n-2*t))%m=z%m from mod).trans (Nat.mod_eq_of_lt valid)
  have r2 : (j*(n-2))%m=n-2*g.val := sub 1 (n-2*g.val) (by omega)
    (by dsimp [m]; omega) (by rw [show n-2*g.val+g.val*(2*1)=n by omega])
  have r6 : (j*(n-6))%m=3*n-6*g.val := sub 3 (3*n-6*g.val) (by omega)
    (by dsimp [m]; omega) (by
      change (3*n-6*g.val+g.val*(2*3))%m=n%m
      rw [show 3*n-6*g.val+g.val*(2*3)=n+m by dsimp [m]; omega,Nat.add_mod_right])
  have r8 : (j*8)%m=8*g.val := by
    have eq : (j*8)%m=(g.val*8)%m := times 4
    rw [eq,mul_comm g.val 8,Nat.mod_eq_of_lt (by dsimp [m]; omega)]
  have ru := scaled_residue (show m*u=D*8 by dsimp [m,n,D]; nlinarith only [four]) j
  have rv := scaled_residue half j
  have rw' := scaled_residue last j
  change m*((j*v)%D)=D*((j*(n-2))%m) at rv
  change m*((j*w)%D)=D*((j*(n-6))%m) at rw'
  rw [r8] at ru
  rw [r2] at rv
  rw [r6] at rw'
  have perm := (labels.map (fun x => (j*x)%D)).sum_eq
  have rs : (j*u)%D+(j*v)%D+(j*w)%D=D := by
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      using perm.trans (by simpa [D,Nat.add_assoc] using sum)
  have ar : (n-2*g.val)+2*g.val=n := by omega
  have br : (3*n-6*g.val)+6*g.val=3*n := by omega
  have pos := Nat.mul_pos np dp
  dsimp only [m] at ru rv rw'
  nlinarith only [congrArg (fun x : ℕ => (2*n)*x) rs,ru,rv,rw',pos,
    congrArg (fun x : ℕ => D*x) ar,congrArg (fun x : ℕ => D*x) br]

end RegularPolygonTiling.CornerArithmetic
