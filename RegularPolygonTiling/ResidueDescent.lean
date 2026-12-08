module

public import RegularPolygonTiling.CornerCap
public import RegularPolygonTiling.AreaSignSearch

@[expose] public section
namespace RegularPolygonTiling
/-- Positivity of the conjugated area, applied to a unit in the positive
half of the polygon circle, fixes the sum of the three angle residues. -/
theorem area_residue_sum (k : Key) (d : LabelledDissection k) (hn : 3≤k.sides)
    (key : 0<k.a ∧ k.a≤k.b ∧ k.b≤k.c ∧ k.a+k.b+k.c=k.denominator)
    (j : ℕ) (cp : j.Coprime (Area.order k)) (half : 2*(j%k.sides)<k.sides) :
    (j*k.a)%k.denominator + (j*k.b)%k.denominator + (j*k.c)%k.denominator =
      k.denominator := by
  obtain ⟨a,ab,bc,sum⟩ := key
  let n := k.sides
  let D := k.denominator
  let R (v : ℕ) := (j*v)%D
  let Q (v : ℕ) := (j*v)/D
  have dp : 0<D := by dsimp [D]; omega
  have dn : D∣Area.order k :=
    dvd_trans (dvd_mul_left D 2) (Nat.dvd_lcm_right k.sides (2*D))
  have cd := cp.of_dvd_right dn
  have pos {v : ℕ} (lo : 0<v) (hi : v<D) : 0<R v := by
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
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) dv (dvd_refl 2) unit2
  have np : 0<n := by dsimp [n]; omega
  have jp : 0<j%n := by
    by_contra! h
    have dv : n∣j := Nat.dvd_iff_mod_eq_zero.mpr (Nat.eq_zero_of_le_zero h)
    exact Nat.not_coprime_of_dvd_of_dvd (by dsimp [n]; omega : 1<n) dv (dvd_refl n) unitN
  have split : 2*j=2*(j%n)+n*(2*(j/n)) := by nlinarith only [Nat.mod_add_div j n]
  have rem : 0<(2*j)%n := by
    rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt half]; omega
  have quo : (2*j)/n = 2*(j/n) := by
    rw [split,Nat.add_mul_div_left _ _ np,Nat.div_eq_of_lt half,zero_add]
  have hs := actual_sign_product k d hn ⟨a,ab,bc,sum⟩ j cp
  change 0≤halfTurnSign (2*j) n * halfTurnSign (j*k.a) D *
    halfTurnSign (j*k.b) D * halfTurnSign (j*k.c) D at hs
  simp only [halfTurnSign,if_neg rem.ne',if_neg ar.ne',if_neg br.ne',if_neg cr.ne',
    quo,pow_mul] at hs
  norm_num at hs
  let total := Q k.a+Q k.b+Q k.c
  have sig : (0:ℤ)≤(-1)^total := by
    simpa only [total,Q,pow_add] using hs
  let res := R k.a+R k.b+R k.c
  have scaled : res+D*total=j*D := by
    dsimp only [res,total,R,Q]
    have x := congrArg (fun w : ℕ => j*w) sum
    nlinarith only [x,Nat.mod_add_div (j*k.a) D,Nat.mod_add_div (j*k.b) D,
      Nat.mod_add_div (j*k.c) D]
  have le : total≤j := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h dp
    nlinarith only [scaled,lt,Nat.zero_le res]
  let L := j-total
  have dL : res=D*L := by
    have eq := congrArg (fun w : ℕ => D*w) (Nat.sub_add_cancel le)
    dsimp only [L]; nlinarith only [scaled,eq]
  have lo : 0<L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at dL
    dsimp [res] at dL; omega
  have hi : L<3 := by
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
    (hs : 0<s) (hp : p.Prime) (sm : CosetSmall N e (s*p) a) : p∣a := by
  by_contra na
  obtain ⟨u,cu,ue⟩ := lift_unit hs ns ce
  have high (l : ℕ) (hl : l<p) (large : p≤3*l) :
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
  · exact top.2 (eq ▸ ev)
  · have prev := high (p-2) (by omega) (by omega)
    have decomp : (u*a)%s+s*(p-1) = (u*a)%s+s*(p-2)+s := by
      rw [show p-1 = (p-2)+1 by omega,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    rw [decomp] at top
    exact prev.2 ((Nat.dvd_add_right prev.1).mp top.1)

private theorem coset_cancel {N e d p a : ℕ} (nd : N∣d) (hd : 0<d) (hp : 0<p)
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
    (ev : 2∣m) (mp : 0<m) (q : ℕ) (qp : 0<q) (a : ℕ)
    (sm : CosetSmall N e (m*q) a) : q∣a := by
  induction q using Nat.strong_induction_on generalizing a with
  | h q ih =>
    by_cases one : q=1
    · simp [one]
    obtain ⟨p,hp,pq⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨l,leq⟩ := pq
    have eq : q=l*p := leq.trans (Nat.mul_comm p l)
    have lp : 0<l := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eq; omega
    have lt : l<q := by rw [eq]; nlinarith [Nat.mul_lt_mul_of_pos_left hp.one_lt lp]
    have mult : m*q=(m*l)*p := by rw [eq,Nat.mul_assoc]
    rw [mult] at sm
    have ns : N∣m*l := nm.trans (dvd_mul_right m l)
    have es : 2∣m*l := ev.trans (dvd_mul_right m l)
    obtain ⟨b,ab⟩ := coset_prime ce ns es (Nat.mul_pos mp lp) hp sm
    have eqb : a=b*p := ab.trans (Nat.mul_comm p b)
    rw [eqb] at sm ⊢
    rw [eq]
    exact Nat.mul_dvd_mul_right p (ih l lt lp b (coset_cancel ns (Nat.mul_pos mp lp) hp.pos sm))

end CornerArithmetic
end RegularPolygonTiling
