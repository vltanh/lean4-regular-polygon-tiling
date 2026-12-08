module

public import RegularPolygonTiling.CornerCap
public import RegularPolygonTiling.AreaSign

@[expose] public section
namespace RegularPolygonTiling
/-- Positivity of the conjugated area, applied to a unit in the positive
half of the polygon circle, fixes the sum of the three angle residues. -/
theorem area_residue_sum (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (j : ℕ) (cp : j.Coprime (Area.order k)) (half : 2*(j%k.sides) < k.sides) :
    (j*k.a)%k.denominator + (j*k.b)%k.denominator + (j*k.c)%k.denominator =
      k.denominator := by
  obtain ⟨a,ab,bc,sum⟩ := key
  let n := k.sides
  let D := k.denominator
  let R (v : ℕ) := (j*v)%D
  let Q (v : ℕ) := (j*v)/D
  change 2*(j%n) < n at half
  have dp : 0 < D := by dsimp [D]; omega
  have dn : D∣Area.order k :=
    dvd_trans (dvd_mul_left D 2) (Nat.dvd_lcm_right k.sides (2*D))
  have cd := cp.of_dvd_right dn
  have pos {v : ℕ} (lo : 0 < v) (hi : v < D) : 0 < R v := by
    by_contra! z
    have dv : D∣j*v := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero z)
    exact (not_le_of_gt hi) (Nat.le_of_dvd lo (cd.symm.dvd_of_dvd_mul_left dv))
  have ar := pos a (by dsimp [D]; omega)
  have br := pos (a.trans_le ab) (by dsimp [D]; omega)
  have cr := pos ((a.trans_le ab).trans_le bc) (by dsimp [D]; omega)
  have unitN := cp.of_dvd_right (Nat.dvd_lcm_left n (2*D))
  have odd : j%2=1 := by
    have unit2 := cp.of_dvd_right ((dvd_mul_right 2 D).trans (Nat.dvd_lcm_right n (2*D)))
    by_contra h
    have dv : 2∣j := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) dv (dvd_refl 2) unit2
  have np : 0 < n := by dsimp [n]; omega
  have jp : 0 < j%n := by
    by_contra! h
    have dv : n∣j := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero h)
    exact Nat.not_coprime_of_dvd_of_dvd (by dsimp [n]; omega : 1 < n) dv (dvd_refl n) unitN
  have split : 2*j=2*(j%n)+n*(2*(j/n)) := by nlinarith only [Nat.mod_add_div j n]
  have rem : 0 < (2*j)%n := by
    rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt half]; omega
  have quo : (2*j)/n = 2*(j/n) := by
    rw [split,Nat.add_mul_div_left _ _ np,Nat.div_eq_of_lt half,zero_add]
  have hs := actual_sign_product k d hn ⟨a,ab,bc,sum⟩ j cp
  change 0 ≤ halfTurnSign (2*j) n * halfTurnSign (j*k.a) D *
    halfTurnSign (j*k.b) D * halfTurnSign (j*k.c) D at hs
  simp only [halfTurnSign,if_neg rem.ne',if_neg (show (j*k.a)%D ≠ 0 from ar.ne'),
    if_neg (show (j*k.b)%D ≠ 0 from br.ne'),if_neg (show (j*k.c)%D ≠ 0 from cr.ne'),
    ← neg_one_pow_eq_pow_mod_two,quo,pow_mul] at hs
  norm_num at hs
  let total := Q k.a+Q k.b+Q k.c
  have sig : (0:ℤ) ≤ (-1)^total := by
    simpa only [total,Q,pow_add] using hs
  let res := R k.a+R k.b+R k.c
  have scaled : res+D*total=j*D := by
    dsimp only [res,total,R,Q]
    have x := congrArg (fun w : ℕ => j*w) sum
    nlinarith only [x,Nat.mod_add_div (j*k.a) D,Nat.mod_add_div (j*k.b) D,
      Nat.mod_add_div (j*k.c) D]
  have le : total ≤ j := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h dp
    nlinarith only [scaled,lt,Nat.zero_le res]
  let L := j-total
  have dL : res=D*L := by
    have eq := congrArg (fun w : ℕ => D*w) (Nat.sub_add_cancel le)
    dsimp only [L]; nlinarith only [scaled,eq]
  have lo : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at dL
    dsimp [res] at dL; omega
  have hi : L < 3 := by
    by_contra! h
    have gt := Nat.mul_le_mul_left D h
    dsimp only [res,R] at dL
    nlinarith only [dL,gt,Nat.mod_lt (j*k.a) dp,Nat.mod_lt (j*k.b) dp,Nat.mod_lt (j*k.c) dp]
  have one : L=1 := by
    by_contra no
    have two : L=2 := by omega
    have f : total=2*(total/2)+1 := by dsimp [L] at two; omega
    rw [f,pow_succ,pow_mul] at sig
    norm_num at sig
  change res=D
  simpa [one] using dL

namespace CornerArithmetic

/-- On this unit coset the image of the given angle is less than a third
of a half-turn. Numerators and denominators need not be relatively prime. -/
def CosetSmall (N e D a : ℕ) : Prop :=
  ∀ j, j.Coprime D → j ≡ e [MOD N] → 3*((j*a)%D) < D

private theorem coset_prime {N e s p a : ℕ} (ce : e.Coprime N) (ns : N∣s) (ev : 2∣s)
    (hs : 0 < s) (hp : p.Prime) (sm : CosetSmall N e (s*p) a) : p∣a := by
  by_contra na
  obtain ⟨u,cu,ue⟩ := lift_unit hs ns ce
  have high (l : ℕ) (hl : l < p) (large : p ≤ 3*l) :
      p∣(u*a)%s+s*l ∧ ¬p∣s := by
    obtain ⟨t,eq⟩ := digit_lift hs hp na l hl
    let j := u+s*t
    have js : j.Coprime s := (Nat.coprime_add_mul_left_left _ _ _).mpr cu
    have ju : j ≡ u [MOD s] := by simp [j,Nat.ModEq]
    have jp : p∣j := by
      by_contra np
      have cp := js.mul_right ((hp.coprime_iff_not_dvd.mpr np).symm)
      have bound := sm j cp ((ju.of_dvd ns).trans ue)
      rw [show (j*a)%(s*p)=(u*a)%s+s*l from eq] at bound
      nlinarith only [bound,Nat.mul_le_mul_left s large,Nat.zero_le ((u*a)%s)]
    have dp : p∣(j*a)%(s*p) :=
      (Nat.dvd_mod_iff (dvd_mul_left p s)).mpr (dvd_mul_of_dvd_left jp _)
    rw [show (j*a)%(s*p)=(u*a)%s+s*l from eq] at dp
    exact ⟨dp,fun ps => Nat.not_coprime_of_dvd_of_dvd hp.one_lt jp ps js⟩
  have two := hp.two_le
  have top := high (p-1) (by omega) (by omega)
  by_cases eq : p=2
  · exact top.2 (by simpa only [eq] using ev)
  · have prev := high (p-2) (by omega) (by omega)
    have decomp : (u*a)%s+s*(p-1) = (u*a)%s+s*(p-2)+s := by
      rw [show p-1 = (p-2)+1 by omega,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    rw [decomp] at top
    exact prev.2 ((Nat.dvd_add_right prev.1).mp top.1)

private theorem coset_cancel {N e d p a : ℕ} (nd : N∣d) (hd : 0 < d) (hp : 0 < p)
    (sm : CosetSmall N e (d*p) (a*p)) : CosetSmall N e d a := by
  intro j hj je
  obtain ⟨k,hk,kj⟩ := lift_unit (Nat.mul_pos hd hp) (dvd_mul_right d p) hj
  have z := sm k hk ((kj.of_dvd nd).trans je)
  rw [← Nat.mul_assoc,Nat.mul_mod_mul_right,show (k*a)%d=(j*a)%d from kj.mul_right a] at z
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  simpa only [Nat.mul_assoc] using z

/-- If all units in one coset put an angle below a third of a half-turn,
its denominator divides any even multiple of the modulus. The induction
removes one prime from the denominator, with its multiplicity, at a time. -/
theorem coset_denominator {N e m : ℕ} (ce : e.Coprime N) (nm : N∣m)
    (ev : 2∣m) (mp : 0 < m) (q : ℕ) (qp : 0 < q) (a : ℕ)
    (sm : CosetSmall N e (m*q) a) : q∣a := by
  induction q using Nat.strong_induction_on generalizing a with
  | h q ih =>
    by_cases one : q=1
    · simp [one]
    obtain ⟨p,hp,pq⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨l,leq⟩ := pq
    have eq : q=l*p := leq.trans (Nat.mul_comm p l)
    have lp : 0 < l := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eq; omega
    have lt : l < q := by rw [eq]; nlinarith [Nat.mul_lt_mul_of_pos_left hp.one_lt lp]
    have mult : m*q=(m*l)*p := by rw [eq,Nat.mul_assoc]
    rw [mult] at sm
    have ns : N∣m*l := nm.trans (dvd_mul_right m l)
    have es : 2∣m*l := ev.trans (dvd_mul_right m l)
    obtain ⟨b,ab⟩ := coset_prime ce ns es (Nat.mul_pos mp lp) hp sm
    have eqb : a=b*p := ab.trans (Nat.mul_comm p b)
    rw [eqb] at sm ⊢
    rw [eq]
    exact mul_dvd_mul (ih l lt lp b (coset_cancel ns (Nat.mul_pos mp lp) hp.pos sm)) (dvd_refl p)


theorem scaled_residue {m D v u : ℕ} (eq : m*v=D*u) (j : ℕ) :
    m*((j*v)%D)=D*((j*u)%m) := by
  calc
    _ = (m*(j*v))%(m*D) := (Nat.mul_mod_mul_left _ _ _).symm
    _ = (D*(j*u))%(D*m) := by
      rw [show m*(j*v)=j*(m*v) by ring,eq,Nat.mul_comm m D]; congr 1 <;> ring
    _ = _ := Nat.mul_mod_mul_left _ _ _

/-- A single tile angle equal to the polygon angle forces the isosceles tip
for every order at least seven. This argument only uses the signed areas
of the congruent tiles together with prime descent. -/
theorem single_corner_isosceles (k : Key) (d : LabelledDissection k) (hn : 7 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (corner : k.sides*k.c=(k.sides-2)*k.denominator) : k.a=k.b := by
  let n := k.sides
  let D := k.denominator
  let m := 2*n
  obtain ⟨ha,ab,bc,sum⟩ := key
  have np : 0 < n := by dsimp [n]; omega
  have dp : 0 < D := by dsimp [D]; omega
  have mp : 0 < m := by dsimp [m]; omega
  have nm : n∣m := dvd_mul_left _ _
  have ev : 2∣m := dvd_mul_right _ _
  have all : Area.order k ∣ m*D := Nat.lcm_dvd (nm.trans (dvd_mul_right m D))
    ⟨n,by dsimp [m,n,D]; ring⟩
  have comp : n*(k.a+k.b)=2*D := by
    have ne : n-2+2=n := by omega
    have eq := congrArg (fun t : ℕ => t*D) ne
    have su := congrArg (fun t : ℕ => n*t) sum
    change n*k.c=(n-2)*D at corner
    nlinarith only [corner,su,eq]
  have small (v : ℕ) (hv : v=k.a ∨ v=k.b) : CosetSmall n 1 (m*D) (m*v) := by
    intro j cop je
    have jn : j%n=1 := (show j%n=1%n from je).trans (Nat.mod_eq_of_lt (by dsimp [n]; omega))
    have cp := cop.of_dvd_right all
    have rs := area_residue_sum k d (by omega) ⟨ha,ab,bc,sum⟩ j cp
      (by change 2*(j%n) < n; rw [jn]; dsimp [n]; omega)
    have decomp : j=1+n*(j/n) := by simpa only [jn] using (Nat.mod_add_div j n).symm
    have multiple : j*k.c=k.c+D*((j/n)*(n-2)) := by
      calc
        _ = (1+n*(j/n))*k.c := congrArg (fun t => t*k.c) decomp
        _ = k.c+(j/n)*(n*k.c) := by ring
        _ = _ := by rw [corner]; ring
    have rc : (j*k.c)%D=k.c := by
      rw [multiple,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by dsimp [D]; omega)]
    change (j*k.a)%D+(j*k.b)%D+(j*k.c)%D=D at rs
    rw [rc] at rs
    have lim : (j*v)%D ≤ k.a+k.b := by rcases hv with rfl|rfl <;> dsimp [D] at * <;> omega
    have strict : 3*((j*v)%D) < D := by
      by_contra! z
      have lo := Nat.mul_le_mul_left n z
      have up := Nat.mul_le_mul_left (3*n) lim
      have big := Nat.mul_le_mul_right D (show 7 ≤ n from hn)
      nlinarith only [lo,up,comp,big,dp]
    rw [show j*(m*v)=m*(j*v) by ring,Nat.mul_mod_mul_left]
    nlinarith only [Nat.mul_lt_mul_of_pos_left strict mp]
  have div (v : ℕ) (hv : v=k.a ∨ v=k.b) : D∣m*v :=
    coset_denominator (Nat.coprime_one_left n) nm ev mp D dp _ (small v hv)
  obtain ⟨A,hA⟩ := div k.a (Or.inl rfl)
  obtain ⟨B,hB⟩ := div k.b (Or.inr rfl)
  have four : A+B=4 := by
    apply Nat.eq_of_mul_eq_mul_left dp
    dsimp only [m] at hA hB
    nlinarith only [hA,hB,comp]
  have ap : 0 < A := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at hA
    exact (Nat.mul_pos mp ha).ne' hA
  have le : A ≤ B := by
    exact Nat.le_of_mul_le_mul_left (show D*A ≤ D*B by rw [← hA,← hB]; exact Nat.mul_le_mul_left m ab) dp
  by_cases eq : A=B
  · exact Nat.eq_of_mul_eq_mul_left mp (by rw [hA,hB,eq])
  have a1 : A=1 := by omega
  have b3 : B=3 := by omega
  let u := if n%2=0 then 1 else 2
  let e := n+u
  have up : 1 ≤ u ∧ u ≤ 2 := by dsimp [u]; split <;> omega
  have eu : e.Coprime m := by
    have uN : u.Coprime n := by
      dsimp [u]
      split
      · exact Nat.coprime_one_left _
      · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have en : e.Coprime n := by
      simpa [e,Nat.add_comm] using (Nat.coprime_add_mul_left_left u n 1).mpr uN
    have odd : e%2=1 := by dsimp [e,u]; split <;> omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣e)).symm.mul_right en
  obtain ⟨j,cp,je⟩ := lift_unit (Nat.mul_pos mp dp) (dvd_mul_right m D) eu
  have en : e%n=u := by
    dsimp [e]; rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by dsimp [n]; omega)]
  have jn : j%n=u := (show j%n=e%n from je.of_dvd nm).trans en
  have rs := area_residue_sum k d (by omega) ⟨ha,ab,bc,sum⟩ j (cp.of_dvd_right all)
    (by change 2*(j%n) < n; rw [jn]; dsimp [n]; omega)
  have h1 := scaled_residue hA j
  have h3 := scaled_residue hB j
  have j1 : (j*A)%m=e := by
    rw [a1,Nat.mul_one]; exact (show j%m=e%m from je).trans (Nat.mod_eq_of_lt (by dsimp [m,e]; omega))
  have j3 : (j*B)%m=n+3*u := by
    rw [b3,show (j*3)%m=(e*3)%m from je.mul_right 3]
    rw [show e*3=(n+3*u)+m by dsimp [m,e]; ring,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by dsimp [m,n]; omega)]
  rw [j1] at h1
  rw [j3] at h3
  change (j*k.a)%D+(j*k.b)%D+(j*k.c)%D=D at rs
  have lb := Nat.mul_le_mul_left m (show (j*k.a)%D+(j*k.b)%D ≤ D by omega)
  dsimp only [m,e] at h1 h3 lb
  have pos := Nat.mul_pos dp (show 0 < u by omega)
  nlinarith only [h1,h3,lb,pos]


private theorem quantized_companions (n D u v w e m : ℕ)
    (nd : 0 < n) (dd : 0 < D) (md : 0 < m) (nm : n∣m) (ev : 2∣m) (ce : e.Coprime n)
    (half : 2*e < n) (short : 3*(n-2*e) < n) (central : n*u=D*2)
    (residues : ∀ j, j.Coprime (m*D) → 2*(j%n) < n →
      (j*u)%D+(j*v)%D+(j*w)%D=D) :
    D∣m*v ∧ D∣m*w := by
  have fn (x : ℕ) (hx : x=v ∨ x=w) : CosetSmall n e (m*D) (m*x) := by
    intro j cp je
    have jn : j%n=e := (show j%n=e%n from je).trans (Nat.mod_eq_of_lt (by omega))
    have rs := residues j cp (by rwa [jn])
    have r := scaled_residue central j
    have ju : (j*2)%n=2*e := (show (j*2)%n=(e*2)%n from je.mul_right 2).trans (by rw [Nat.mul_comm e 2,Nat.mod_eq_of_lt half])
    rw [ju] at r
    have t : n*((j*v)%D+(j*w)%D)=D*(n-2*e) := by
      have eq := congrArg (fun z : ℕ => n*z) rs
      have back := congrArg (fun z : ℕ => D*z) (Nat.sub_add_cancel half.le)
      nlinarith only [eq,back,r]
    have le : n*((j*x)%D) ≤ D*(n-2*e) := by
      rcases hx with rfl|rfl <;> rw [← t] <;> apply Nat.mul_le_mul_left <;> omega
    have small : 3*((j*x)%D) < D := by
      by_contra! no
      have low := Nat.mul_le_mul_left n no
      have high := Nat.mul_lt_mul_of_pos_left short dd
      nlinarith only [low,le,high]
    rw [show j*(m*x)=m*(j*x) by ring,Nat.mul_mod_mul_left]
    nlinarith only [Nat.mul_lt_mul_of_pos_left small md]
  exact ⟨coset_denominator ce nm ev md D dd _ (fn v (Or.inl rfl)),
    coset_denominator ce nm ev md D dd _ (fn w (Or.inr rfl))⟩

/-- At odd orders and at multiples of four, the two angles complementary to
one tile angle of 2π/n must coincide. The argument applies to any labelling
of the three entries and uses no condition on the equations at corners. -/
theorem central_angle_companions (k : Key) (d : LabelledDissection k)
    (hn : 7 ≤ k.sides) (parity : k.sides%2=1 ∨ k.sides%4=0)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (u v w : ℕ) (labels : [u,v,w].Perm [k.a,k.b,k.c])
    (central : k.sides*u=k.denominator*2) : v=w := by
  let n := k.sides
  let D := k.denominator
  have np : 0 < n := by dsimp [n]; omega
  have dp : 0 < D := by obtain ⟨_,_,_,_⟩ := key; dsimp [D]; omega
  obtain ⟨m,e,mp,nm,ev,ce,half,short,target⟩ :
      ∃ m e : ℕ, 0 < m ∧ n∣m ∧ 2∣m ∧ e.Coprime n ∧ 2*e < n ∧
        3*(n-2*e) < n ∧ m*(n-2*e)=2*n := by
    rcases parity with odd|four
    · change n%2=1 at odd
      let e := n/2
      have ne : n=1+e*2 := by dsimp [e]; omega
      have ce : e.Coprime n := by
        exact (congrArg (fun z : ℕ => e.Coprime z) ne).mpr (by simp)
      refine ⟨2*n,e,by omega,dvd_mul_left _ _,dvd_mul_right _ _,ce,by omega,by omega,?_⟩
      rw [show n-2*e=1 by omega,Nat.mul_one]
    · change n%4=0 at four
      let e := n/2-1
      have ne : n=2+e*2 := by dsimp [e]; omega
      have e2 : e.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [e]; omega : ¬2∣e)).symm
      have ce : e.Coprime n := by
        exact (congrArg (fun z : ℕ => e.Coprime z) ne).mpr (by simpa using e2)
      refine ⟨n,e,np,dvd_refl _,by omega,ce,by omega,by omega,?_⟩
      rw [show n-2*e=2 by omega,Nat.mul_comm]
  have all : Area.order k ∣ m*D :=
    Nat.lcm_dvd (nm.trans (dvd_mul_right m D)) (mul_dvd_mul ev (dvd_refl D))
  have residues (j : ℕ) (cp : j.Coprime (m*D)) (h : 2*(j%n) < n) :
      (j*u)%D+(j*v)%D+(j*w)%D=D := by
    have sum := (labels.map (fun x => (j*x)%D)).sum_eq
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      using sum.trans (by simpa [D,Nat.add_assoc] using area_residue_sum k d (by omega) key j (cp.of_dvd_right all) h)
  obtain ⟨dv,dw⟩ := quantized_companions n D u v w e m np dp mp nm ev ce half short central residues
  obtain ⟨j,cp,je⟩ := lift_unit (Nat.mul_pos mp dp) (nm.trans (dvd_mul_right m D)) ce
  have jn : j%n=e := (show j%n=e%n from je).trans (Nat.mod_eq_of_lt (by omega))
  have rs := residues j cp (by rwa [jn])
  have rr := scaled_residue (show k.sides*u=k.denominator*2 from central) j
  rw [show (j*2)%n=2*e from (show (j*2)%n=(e*2)%n from je.mul_right 2).trans (by rw [Nat.mul_comm e 2,Nat.mod_eq_of_lt half])] at rr
  have mass : m*((j*v)%D+(j*w)%D)=2*D := by
    have h1 := congrArg (fun x : ℕ => n*m*x) rs
    have h2 := congrArg (fun x : ℕ => m*x) rr
    have h3 := congrArg (fun x : ℕ => D*x) target
    have h4 := congrArg (fun x : ℕ => D*m*x) (Nat.sub_add_cancel half.le)
    apply Nat.eq_of_mul_eq_mul_left np
    nlinarith only [h1,h2,h3,h4]
  have cd := cp.of_dvd_right (dvd_mul_left D m)
  have valid (x : ℕ) (hx : x∈[u,v,w]) : 0 < x ∧ x < D := by
    have hh := labels.mem_iff.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    obtain ⟨a,ab,bc,su⟩ := key
    dsimp [D]; rcases hh with rfl|rfl|rfl <;> omega
  have pos (x : ℕ) (hx : x∈[u,v,w]) : 0 < (j*x)%D := by
    obtain ⟨lo,hi⟩ := valid x hx
    by_contra! z
    have dv := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero z)
    exact (not_le_of_gt hi) (Nat.le_of_dvd lo (cd.symm.dvd_of_dvd_mul_left dv))
  obtain ⟨A,a⟩ := dv
  obtain ⟨B,b⟩ := dw
  have ra := scaled_residue a j
  have rb := scaled_residue b j
  have one : (j*A)%m+(j*B)%m=2 := by
    apply Nat.eq_of_mul_eq_mul_left dp
    nlinarith only [mass,ra,rb]
  have posa : 0 < (j*A)%m := by
    have h := Nat.mul_pos mp (pos v (by simp))
    by_contra! z; rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at ra; omega
  have posb : 0 < (j*B)%m := by
    have h := Nat.mul_pos mp (pos w (by simp))
    by_contra! z; rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at rb; omega
  have same : j*v ≡ j*w [MOD D] := by
    change (j*v)%D=(j*w)%D
    apply Nat.eq_of_mul_eq_mul_left mp
    rw [ra,rb,show (j*A)%m=(j*B)%m by omega]
  exact (Nat.ModEq.cancel_left_of_coprime cd.symm same).eq_of_lt_of_lt
    (valid v (by simp)).2 (valid w (by simp)).2


private theorem companions_mod_four_two (k : Key) (d : LabelledDissection k)
    (hn : 25 ≤ k.sides) (two : k.sides%4=2)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (u v w : ℕ) (labels : [u,v,w].Perm [k.a,k.b,k.c])
    (central : k.sides*u=k.denominator*2) : v=w := by
  let n := k.sides
  let D := k.denominator
  let H := n/2
  let e := H-2
  let f := H-4
  change n%4=2 at two
  change 25 ≤ n at hn
  have np : 0 < n := by omega
  have dp : 0 < D := by obtain ⟨_,_,_,_⟩ := key; dsimp [D]; omega
  have nH : n=2*H := by dsimp [H]; omega
  have ev : 2∣n := ⟨H,nH⟩
  have e2 : e.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [e,H]; omega : ¬2∣e)).symm
  have f2 : f.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [f,H]; omega : ¬2∣f)).symm
  have ce : e.Coprime n := by
    have fact : n=4+e*2 := by dsimp [e,H]; omega
    have h : e.Coprime (4+e*2) := by simpa using (e2.mul_right e2 : e.Coprime (2*2))
    exact fact.symm ▸ h
  have cf : f.Coprime n := by
    have fact : n=8+f*2 := by dsimp [f,H]; omega
    have h : f.Coprime (8+f*2) := by simpa using ((f2.mul_right f2).mul_right f2 : f.Coprime (2*2*2))
    exact fact.symm ▸ h
  have he : 2*e < n := by dsimp [e,H]; omega
  have hf : 2*f < n := by dsimp [f,H]; omega
  have all : Area.order k∣n*D :=
    Nat.lcm_dvd (dvd_mul_right n D) (mul_dvd_mul ev (dvd_refl D))
  have residues (j : ℕ) (cp : j.Coprime (n*D)) (h : 2*(j%n) < n) :
      (j*u)%D+(j*v)%D+(j*w)%D=D := by
    have sum := (labels.map (fun x => (j*x)%D)).sum_eq
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
      using sum.trans (by simpa [D,Nat.add_assoc] using area_residue_sum k d (by omega) key j (cp.of_dvd_right all) h)
  obtain ⟨⟨A,a⟩,⟨B,b⟩⟩ := quantized_companions n D u v w e n np dp np
    (dvd_refl n) ev ce he (by dsimp [e,H]; omega) central residues
  have check (g : ℕ) (unit : g.Coprime n) (half : 2*g < n) :
      2*g+(g*A)%n+(g*B)%n=n := by
    obtain ⟨j,cj,jg⟩ := lift_unit (Nat.mul_pos np dp) (dvd_mul_right n D) unit
    have gj : j%n=g := (show j%n=g%n from jg).trans (Nat.mod_eq_of_lt (by omega))
    have sum := congrArg (fun h : ℕ => n*h) (residues j cj (by rwa [gj]))
    have r := scaled_residue central j
    have x := scaled_residue a j
    have y := scaled_residue b j
    rw [show (j*2)%n=2*g from (show (j*2)%n=(g*2)%n from jg.mul_right 2).trans (by rw [Nat.mul_comm g 2,Nat.mod_eq_of_lt half])] at r
    rw [show (j*A)%n=(g*A)%n from jg.mul_right A] at x
    rw [show (j*B)%n=(g*B)%n from jg.mul_right B] at y
    apply Nat.eq_of_mul_eq_mul_left dp
    nlinarith only [sum,r,x,y]
  have eSum := check e ce he
  have fSum := check f cf hf
  have noOne (X : ℕ) (ef : (e*X)%n=1) : 8 < (f*X)%n := by
    have dev : e*X≡1 [MOD n] := ef.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
    have oe : X%2=1 := by
      have eq := dev.of_dvd ev
      change (e*X)%2=1%2 at eq
      by_contra! z
      rw [Nat.mul_mod,show X%2=0 by omega,Nat.mul_zero] at eq; omega
    have hh : H*X≡H [MOD n] := by
      have xx : X=1+2*(X/2) := by omega
      have zz : H*X=H+n*(X/2) := by
        rw [nH]
        linear_combination H*xx
      simp [zz,Nat.ModEq]
    have eq : f*X+H ≡ (H+2)+H [MOD n] := by
      calc
        _ ≡ f*X+H*X [MOD n] := (Nat.ModEq.refl _).add hh.symm
        _ = 2*(e*X) := by
          have eH : f+H=2*e := by dsimp [e,f,H]; omega
          rw [← Nat.add_mul,eH,Nat.mul_assoc]
        _ ≡ 2*1 [MOD n] := dev.mul_left 2
        _ ≡ (H+2)+H [MOD n] := by
          change (2*1)%n=((H+2)+H)%n
          rw [show (H+2)+H=2+n by omega,Nat.add_mod_right]
    have ee := Nat.ModEq.add_right_cancel' H eq
    have rr : (f*X)%n=H+2 := (show (f*X)%n=(H+2)%n from ee).trans (Nat.mod_eq_of_lt (by omega))
    dsimp [H] at rr; omega
  have valid (x : ℕ) (hx : x∈[u,v,w]) : 0 < x ∧ x < D := by
    have hh := labels.mem_iff.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    obtain ⟨a,ab,bc,su⟩ := key
    dsimp [D]; rcases hh with rfl|rfl|rfl <;> omega
  have pos (X x : ℕ) (small : x∈[u,v,w]) (scale : n*x=D*X) : 0 < (e*X)%n := by
    have ⟨lo,hi⟩ := valid x small
    have xpos : 0 < X := by
      by_contra! no; rw [Nat.eq_zero_of_le_zero no,Nat.mul_zero] at scale
      exact (Nat.mul_pos np lo).ne' scale
    have xlt : X < n := by
      by_contra! no
      have le := Nat.mul_le_mul_left D no
      have lt := Nat.mul_lt_mul_of_pos_left hi np
      nlinarith only [scale,le,lt]
    by_contra! z
    have div := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero z)
    exact xlt.not_ge (Nat.le_of_dvd xpos (ce.symm.dvd_of_dvd_mul_left div))
  have x := pos A v (by simp) a
  have y := pos B w (by simp) b
  have geA : (e*A)%n≠1 := by
    intro eq; have bound := noOne A eq; dsimp only [f] at fSum bound; omega
  have geB : (e*B)%n≠1 := by
    intro eq; have bound := noOne B eq; dsimp only [f] at fSum bound; omega
  have same : e*A ≡ e*B [MOD n] := by
    change (e*A)%n=(e*B)%n
    dsimp only [e] at eSum x y geA geB ⊢; omega
  have low (X x : ℕ) (small : x∈[u,v,w]) (scale : n*x=D*X) : X < n := by
    have lt := Nat.mul_lt_mul_of_pos_left (valid x small).2 np
    by_contra! no
    nlinarith only [lt,scale,Nat.mul_le_mul_left D no]
  have equal := (Nat.ModEq.cancel_left_of_coprime ce.symm same).eq_of_lt_of_lt
    (low A v (by simp) a) (low B w (by simp) b)
  exact Nat.eq_of_mul_eq_mul_left np (by rw [a,b,equal])

/-- For every large order, a tile angle equal to the angle subtended at the
polygon center forces the remaining angles equal. The proof also covers the
orders 30 and 42 and makes no assumption about the corner incidences. -/
theorem central_angle_isosceles (k : Key) (d : LabelledDissection k) (hn : 25 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (u v w : ℕ) (labels : [u,v,w].Perm [k.a,k.b,k.c])
    (central : k.sides*u=k.denominator*2) : v=w := by
  by_cases parity : k.sides%2=1 ∨ k.sides%4=0
  · exact central_angle_companions k d (by omega) parity key u v w labels central
  · exact companions_mod_four_two k d hn (by omega) key u v w labels central

end CornerArithmetic
end RegularPolygonTiling
