module

public import RegularPolygonTiling.ConjugateArea

@[expose] public section

namespace RegularPolygonTiling

/-- The sign of sin(πp/d), using quotient and remainder of the angle index. -/
def halfTurnSign (p d : ℕ) : ℤ :=
  if p % d = 0 then 0 else (-1 : ℤ)^((p/d) % 2)

private theorem halfTurnScale (p d : ℕ) (hd : 0 < d) :
    ∃ u : ℝ, 0 < u ∧ Real.sin (Real.pi*(p:ℝ)/d) = (halfTurnSign p d : ℝ)*u := by
  let r := p%d
  let q := p/d
  have dn : (0:ℝ) < d := by exact_mod_cast hd
  have decomp : (p:ℝ) = (r:ℝ)+(q:ℝ)*(d:ℝ) := by
    exact_mod_cast (show p = r+q*d by simpa [r,q,Nat.mul_comm] using (Nat.mod_add_div p d).symm)
  have phase : Real.pi*(p:ℝ)/d = Real.pi*(r:ℝ)/d + (q:ℝ)*Real.pi := by
    rw [decomp]
    field_simp [dn.ne'] <;> ring
  rw [phase,Real.sin_add_nat_mul_pi]
  by_cases z : r=0
  · refine ⟨1,by norm_num,?_⟩
    simp [halfTurnSign,show p%d=0 from z,z]
  · have rp : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero z
    have bound : (r:ℝ) < d := by exact_mod_cast Nat.mod_lt p hd
    refine ⟨Real.sin (Real.pi*(r:ℝ)/d),Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ dn).mpr (mul_lt_mul_of_pos_left bound Real.pi_pos)),?_⟩
    rw [halfTurnSign, if_neg (show p%d≠0 from z), ← neg_one_pow_eq_pow_mod_two]
    simp [q]

def signProduct (k : Key) (j : ℕ) : ℤ :=
  halfTurnSign (2*j) k.sides * halfTurnSign (j*k.a) k.denominator *
    halfTurnSign (j*k.b) k.denominator * halfTurnSign (j*k.c) k.denominator

def areaSignTest (k : Key) : Bool :=
  (List.range (Area.order k)).all fun j =>
    decide (Nat.Coprime j (Area.order k) → 0 ≤ signProduct k j)

theorem actual_sign_product (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator)
    (j : ℕ) (cop : Nat.Coprime j (Area.order k)) : 0 ≤ signProduct k j := by
  have dpos : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
  obtain ⟨x,hx,ex⟩ := halfTurnScale (2*j) k.sides (by omega)
  obtain ⟨a,ha,ea⟩ := halfTurnScale (j*k.a) k.denominator dpos
  obtain ⟨b,hb,eb⟩ := halfTurnScale (j*k.b) k.denominator dpos
  obtain ⟨c,hc,ec⟩ := halfTurnScale (j*k.c) k.denominator dpos
  have h := area_conjugate_sign k d hn key j cop
  push_cast at ex ea eb ec
  rw [show 2*Real.pi*(j:ℝ) = Real.pi*(2*(j:ℝ)) by ring,
      show Real.pi*(j:ℝ)*k.a = Real.pi*((j:ℝ)*k.a) by ring,
      show Real.pi*(j:ℝ)*k.b = Real.pi*((j:ℝ)*k.b) by ring,
      show Real.pi*(j:ℝ)*k.c = Real.pi*((j:ℝ)*k.c) by ring,ex,ea,eb,ec] at h
  have signed : 0 ≤ (signProduct k j : ℝ)*(x*a*b*c) := by
    unfold signProduct
    push_cast
    convert h using 1 <;> ring
  exact_mod_cast (nonneg_of_mul_nonneg_left signed (by positivity : 0 < x*a*b*c))

theorem actual_area_sign (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator) :
    areaSignTest k = true := by
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (actual_sign_product k d hn key j)

end RegularPolygonTiling
