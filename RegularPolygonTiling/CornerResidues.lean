module

public import RegularPolygonTiling.TileImages
public import RegularPolygonTiling.LocalVertexWeights

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.ConjugateTiling
open Fan CornerArithmetic

/-- On an original corner the conjugated weighted angle has the correct
fractional part already. An upper bound below one full half-turn therefore
determines it exactly. -/
private theorem weighted_exact (k : Key) (v : Counts) (j : ℕ) (hn : 0 < k.sides)
    (hd : 0 < k.denominator) (weight : v.weight k=cornerAngle k.sides)
    (hpos : 0 < j%k.sides) (half : 2*(j%k.sides) < k.sides)
    (upper : v.p*residueAngle k j k.a+v.q*residueAngle k j k.b+v.r*residueAngle k j k.c
      ≤1-2*((j%k.sides : ℕ):ℝ)/k.sides) :
    k.sides*(v.p*((j*k.a)%k.denominator)+v.q*((j*k.b)%k.denominator)+v.r*((j*k.c)%k.denominator))=
      k.denominator*(k.sides-2*(j%k.sides)) := by
  let n := k.sides
  let D := k.denominator
  let R (a : ℕ) := (j*a)%D
  let Q (a : ℕ) := (j*a)/D
  let W := v.p*R k.a+v.q*R k.b+v.r*R k.c
  let H := v.p*Q k.a+v.q*Q k.b+v.r*Q k.c
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have dp : 0 < (D:ℝ) := by exact_mod_cast hd
  have original : ((v.p*k.a+v.q*k.b+v.r*k.c : ℕ):ℚ)*n=(D:ℚ)*((n:ℚ)-2) := by
    change ((v.p*k.a+v.q*k.b+v.r*k.c : ℕ):ℚ)/D=1-2/(n:ℚ) at weight
    field_simp [show (D:ℚ)≠0 by exact_mod_cast hd.ne',show (n:ℚ)≠0 by exact_mod_cast hn.ne'] at weight
    linarith
  have ori : ((v.p*k.a+v.q*k.b+v.r*k.c : ℕ):ℝ)*n=(D:ℝ)*((n:ℝ)-2) := by exact_mod_cast original
  have decomp (a : ℕ) : (R a:ℝ)+(D:ℝ)*(Q a:ℝ)=(j:ℝ)*(a:ℝ) := by exact_mod_cast Nat.mod_add_div (j*a) D
  have rem : ((j%n:ℕ):ℝ)+(n:ℝ)*((j/n:ℕ):ℝ)=j := by exact_mod_cast Nat.mod_add_div j n
  let z : ℤ := (j:ℤ)-1-2*((j/n:ℕ):ℤ)-(H:ℤ)
  have delta : (W:ℝ)/D-(1-2*((j%n:ℕ):ℝ)/n)=(z:ℝ) := by
    dsimp only [z,H,W]
    push_cast at ori ⊢
    simp only [Int.ofNat_ediv_ofNat,Int.cast_natCast]
    field_simp [np.ne',dp.ne']
    linear_combination (v.p:ℝ)*n*decomp k.a + (v.q:ℝ)*n*decomp k.b +
      (v.r:ℝ)*n*decomp k.c + (j:ℝ)*ori + (2:ℝ)*D*rem
  have bound : (W:ℝ)/D ≤ 1-2*((j%n:ℕ):ℝ)/n := by
    dsimp [W,R]
    push_cast
    simpa only [residueAngle,mul_div_assoc,add_div] using upper
  have zn : (z:ℝ) ≤ 0 := by linarith
  have nz : (-1:ℝ) < z := by
    have rw0 : (0:ℝ) ≤ (W:ℝ)/D := div_nonneg (Nat.cast_nonneg _) dp.le
    have rpos : (0:ℝ) < (j%n:ℕ) := by exact_mod_cast hpos
    have rp := div_pos (mul_pos two_pos rpos) np
    linarith
  have ez : z=0 := by
    have l : (-1:ℤ) < z := by exact_mod_cast nz
    have u : z ≤ 0 := by exact_mod_cast zn
    omega
  rw [ez,Int.cast_zero] at delta
  change n*W=D*(n-2*(j%n))
  have realEq : (n:ℝ)*(W:ℝ)=(D:ℝ)*((n:ℝ)-(2:ℝ)*((j%n:ℕ):ℝ)) := by
    field_simp [np.ne',dp.ne'] at delta
    linarith
  have le : 2*(j%n) ≤ n := half.le
  exact_mod_cast (show ((n*W:ℕ):ℝ)=((D*(n-2*(j%n)):ℕ):ℝ) by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat]
    exact realEq)

/-- Changing the common denominator multiplies every residue by the same
integer. A character of the smaller period lifts to one of the full mesh. -/
theorem galois_corner_of_bound (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (x : Point) (hx : x∈polygonCorners k.sides)
    (bound : ∀ j : ℕ, j.Coprime (mesh k) → 2*(j%k.sides) < k.sides →
      let v := vertexCounts d.pieces x
      v.p*residueAngle k j k.a+v.q*residueAngle k j k.b+v.r*residueAngle k j k.c
        ≤1-2*((j%k.sides:ℕ):ℝ)/k.sides) : GaloisCorner k (vertexCounts d.pieces x) := by
  let n := k.sides
  let D := k.denominator
  let M := Nat.lcm n D
  let v := vertexCounts d.pieces x
  have npos : 0 < n := by omega
  have dpos : 0 < D := by obtain ⟨a,ab,bc,t⟩ := key; dsimp [D]; omega
  have nm : n∣M := Nat.dvd_lcm_left _ _
  have dm : D∣M := Nat.dvd_lcm_right _ _
  have nmesh : n∣mesh k := by refine ⟨4*D,?_⟩; dsimp [mesh,n,D]; ring
  have dmesh : D∣mesh k := by exact dvd_mul_left _ _
  have common : M∣mesh k := Nat.lcm_dvd nmesh dmesh
  have area : Area.order k∣mesh k := by
    apply Nat.lcm_dvd nmesh
    refine ⟨2*n,?_⟩; dsimp [mesh,n]; ring
  intro s hs small
  obtain ⟨j,hj,eq⟩ := lift_unit (show 0 < mesh k by dsimp [mesh]; exact Nat.mul_pos (Nat.mul_pos (by decide) npos) dpos) common hs
  have ej : j%n=s.val%n := eq.of_dvd nm
  have ed : j≡s.val [MOD D] := eq.of_dvd dm
  have half : 2*(j%n) < n := ej ▸ small
  have cop := (Nat.Coprime.of_dvd_right nmesh hj)
  have pos : 0 < j%n := by
    by_contra! zero
    have dvd := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero zero)
    have one := Nat.eq_one_of_dvd_coprimes cop dvd (dvd_refl n)
    omega
  have base := weighted_exact k v j npos dpos ((labelled_vertex_weights k d hn).1 x hx).2 pos half (bound j hj half)
  have ang := area_residue_sum k d hn key j (Nat.Coprime.of_dvd_right area hj) half
  let h := M/D
  have hm : h*D=M := Nat.div_mul_cancel dm
  have scale (a : ℕ) : (s.val*a*h)%M=h*((j*a)%D) := by
    rw [← hm,show s.val*a*h=h*(s.val*a) by ring,Nat.mul_mod_mul_left]
    exact congrArg (h*·) (ed.mul_right a).symm
  change (s.val*k.a*h)%M+(s.val*k.b*h)%M+(s.val*k.c*h)%M=M ∧
    n*(v.p*((s.val*k.a*h)%M)+v.q*((s.val*k.b*h)%M)+v.r*((s.val*k.c*h)%M))=M*(n-2*(s.val%n))
  rw [scale,scale,scale]
  constructor
  · rw [← Nat.mul_add,← Nat.mul_add,ang,hm]
  · calc
      _ = h*(n*(v.p*((j*k.a)%D)+v.q*((j*k.b)%D)+v.r*((j*k.c)%D))) := by ring
      _ = M*(n-2*(s.val%n)) := by rw [base,← Nat.mul_assoc,hm,ej]

end RegularPolygonTiling.ConjugateTiling
