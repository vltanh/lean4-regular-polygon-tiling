module

public import RegularPolygonTiling.IntervalUnit

@[expose] public section
namespace RegularPolygonTiling.CornerArithmetic

/-- A unit just above n or 2n, with an offset at most four. The offset
avoids the prime divisors of 6 and is itself prime to n. -/
private theorem thirds_unit (n c : ℕ) (which : c=1 ∨ c=2) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 4 ∧ (c*n+u).Coprime (6*n) := by
  let u := if (c*n)%2=0 then (if (c*n)%3=2 then 3 else 1)
    else (if (c*n)%3=1 then 4 else 2)
  let e := c*n+u
  have un : u.Coprime n := by
    dsimp only [u]
    split
    · split
      · apply Nat.prime_three.coprime_iff_not_dvd.mpr
        rcases which with rfl|rfl <;> omega
      · exact Nat.coprime_one_left _
    · have odd : (2:ℕ).Coprime n := by
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        rcases which with rfl|rfl <;> omega
      split
      · exact odd.mul_left odd
      · exact odd
  have en : e.Coprime n := by
    change (c*n+u).Coprime n
    rw [Nat.add_comm,Nat.mul_comm c n,Nat.coprime_add_mul_left_left]
    exact un
  have odd : e.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    dsimp [e,u]; split <;> split <;> omega : ¬2∣e)).symm
  have three : e.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by
    dsimp [e,u]; split <;> split <;> omega : ¬3∣e)).symm
  refine ⟨u,?_,?_,(odd.mul_right three).mul_right en⟩ <;> dsimp [u] <;> split <;> split <;> decide

/-- Neither small-angle template 2π/(3n), 4π/(3n) can accompany a
half-corner angle for a congruent dissection at an order above 420. -/
theorem thirds_half_impossible (k : Key) (d : LabelledDissection k) (hn : 421 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (v : ℕ) (rest : v=k.b ∨ v=k.c)
    (half : (2*k.sides)*v=k.denominator*(k.sides-2))
    (small : (3*k.sides)*k.a=2*k.denominator ∨ (3*k.sides)*k.a=4*k.denominator) : False := by
  let n := k.sides
  let D := k.denominator
  have large : 421 ≤ n := hn
  have dp : 0 < D := by obtain ⟨_,_,_,_⟩ := key; dsimp [D]; omega
  obtain ⟨c,t,which,tiny⟩ : ∃ c t : ℕ, ((c=1 ∧ t=2) ∨ (c=2 ∧ t=4)) ∧
      (3*n)*k.a=D*t := by
    rcases small with h|h
    · exact ⟨1,2,Or.inl ⟨rfl,rfl⟩,h.trans (Nat.mul_comm _ _)⟩
    · exact ⟨2,4,Or.inr ⟨rfl,rfl⟩,h.trans (Nat.mul_comm _ _)⟩
  obtain ⟨u,up,us,ce⟩ := thirds_unit n c (which.imp And.left And.left)
  let e := c*n+u
  let m := 6*n
  have nm : n∣m := dvd_mul_left _ _
  have m2 : 2*n∣m := ⟨3,by dsimp [m]; ring⟩
  have m3 : 3*n∣m := ⟨2,by dsimp [m]; ring⟩
  have all : Area.order k∣m*D := Nat.lcm_dvd (nm.trans (dvd_mul_right m D))
    ⟨3*n,by dsimp [m,n,D]; ring⟩
  obtain ⟨j,unit,cong⟩ := lift_unit (Nat.mul_pos (by dsimp [m]; omega : 0 < m) dp)
    (dvd_mul_right m D) (show e.Coprime m from ce)
  have eu : e%n=u := by
    change (c*n+u)%n=u
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have jn : j%n=u := (show j%n=e%n from cong.of_dvd nm).trans eu
  have rs := area_residue_sum k d (by omega) key j (unit.of_dvd_right all)
    (by change 2*(j%n) < n; rw [jn]; omega)
  change (j*k.a)%D+(j*k.b)%D+(j*k.c)%D=D at rs
  have bound : (j*k.a)%D+(j*v)%D ≤ D := by rcases rest with rfl|rfl <;> omega
  have odd : e%2=1 := by
    have he := ce.of_dvd_right (show 2∣6*n from ⟨3*n,by ring⟩)
    by_contra bad
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (by change 2∣e; omega) (dvd_refl 2) he
  have el : e=2*(e/2)+1 := by omega
  have ec : c ≤ e/2 := by rcases which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> dsimp [e] at * <;> omega
  have eh : e*(n-2)=(n-2*u)+(2*n)*(e/2-c) := by
    have y := congrArg (fun x : ℕ => x*n) el
    have o := congrArg (fun x : ℕ => x*e) (show n-2+2=n by omega)
    have p := congrArg (fun x : ℕ => x*n) (Nat.sub_add_cancel ec)
    have q : n-2*u+2*u=n := by omega
    have eq : e=c*n+u := rfl
    nlinarith only [y,o,p,q,eq]
  have rHalf : (j*(n-2))%(2*n)=n-2*u := by
    have eq : (j*(n-2))%(2*n)=(e*(n-2))%(2*n) := (cong.of_dvd m2).mul_right (n-2)
    rw [eq]
    rw [eh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have rSmall : (j*t)%(3*n)=2*n+t*u := by
    have eq : (j*t)%(3*n)=(e*t)%(3*n) := (cong.of_dvd m3).mul_right t
    rw [eq]
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show e*2=2*n+2*u by dsimp [e]; ring,Nat.mod_eq_of_lt (by omega)]
    · rw [show e*4=(2*n+4*u)+(3*n)*2 by dsimp [e]; ring,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
  have aa := scaled_residue tiny j
  have vv := scaled_residue half j
  change (2*n)*((j*v)%D)=D*((j*(n-2))%(2*n)) at vv
  rw [rSmall] at aa
  rw [rHalf] at vv
  have six := Nat.mul_le_mul_left (6*n) bound
  have tooSmall := Nat.mul_lt_mul_of_pos_right (show 6*u < n by omega) dp
  have q := congrArg (fun x : ℕ => D*x) (show n-2*u+2*u=n by omega)
  nlinarith only [aa,vv,six,tooSmall,q,Nat.zero_le (D*t*u)]

end RegularPolygonTiling.CornerArithmetic
