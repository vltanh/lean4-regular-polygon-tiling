module

public import RegularPolygonTiling.FirstPolygonSide
public import RegularPolygonTiling.PolygonArea

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

/-- The isosceles triangle whose largest angle equals a polygon corner. -/
def tipAngles (n : ℕ) : List ℝ :=
  letI := Fan.twoAtLeastTwo
  [1/(n : ℝ), 1/(n : ℝ), 1-2/(n : ℝ)]

private def tipKey (n : ℕ) : Key := ⟨n, 1, 1, n-2, n⟩

private theorem tipKey_angles (n : ℕ) (hn : 3 ≤ n) : (tipKey n).angles = tipAngles n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : 2 ≤ n := by omega
  simp [tipKey, Key.angles, Key.rationals, tipAngles, Nat.cast_sub hn2, sub_div, hn0]

/-- Each allowed order has a unit of ℤ/(2n) strictly between 1 and n-1. -/
theorem interior_unit (n : ℕ) (hn : AllowedOrder n) :
    ∃ j : ℕ, 1 < j ∧ j+1 < n ∧ j.Coprime (2*n) := by
  obtain ⟨h₀,h₃,h₄,h₆⟩ := hn
  have reduce (j b k : ℕ) (hj : Odd j) (hb : 0 < b)
      (e : 2*n = 2^b + k*j) : j.Coprime (2*n) := by
    rw [e, Nat.coprime_add_mul_right_right, Nat.coprime_pow_right_iff hb]
    exact Nat.coprime_two_right.mpr hj
  by_cases ho : n % 2 = 1
  · let j := n-2
    refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega,
      reduce j 2 2 ?_ (by decide) ?_⟩
    · exact ⟨j/2, by dsimp [j]; omega⟩
    · dsimp [j]; norm_num; omega
  by_cases h4 : n % 4 = 0
  · let j := n/2-1
    refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega,
      reduce j 2 4 ?_ (by decide) ?_⟩
    · exact ⟨j/2, by dsimp [j]; omega⟩
    · dsimp [j]; norm_num; omega
  · let j := n/2-2
    refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega,
      reduce j 3 4 ?_ (by decide) ?_⟩
    · exact ⟨j/2, by dsimp [j]; omega⟩
    · dsimp [j]; norm_num; omega

/-- Clearing the denominators of cos θ = (z + z⁻¹)/2 gives a rational
polynomial. Its zeros include every primitive conjugate of z. -/
private def tipPolynomial (n m : ℕ) (x y : ℤ) : Polynomial ℚ :=
  let Z := Polynomial.X (R := ℚ)
  let C := Polynomial.C (R := ℚ)
  C (n : ℚ) * (C (x : ℚ)*Z + C (y : ℚ)*(Z^2+1))^2 +
    C (m : ℚ) * ((Z^2+1)^2-4*Z^2)

def unitAt (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ)*Complex.I)

theorem doubled_cos (θ : ℝ) :
    2*(Real.cos θ : ℂ)*unitAt θ = (unitAt θ)^2+1 := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  have inv : Complex.exp (-(θ : ℂ)*Complex.I) = (unitAt θ)⁻¹ := by
    rw [neg_mul, Complex.exp_neg]; rfl
  change (unitAt θ + Complex.exp (-(θ : ℂ)*Complex.I)) * unitAt θ = _
  have hz : unitAt θ ≠ 0 := Complex.exp_ne_zero _
  rw [inv, add_mul, inv_mul_cancel₀ hz, sq]

private theorem tipPolynomial_zero (n m : ℕ) (x y : ℤ) (θ : ℝ) :
    Polynomial.aeval (unitAt θ) (tipPolynomial n m x y) = 0 ↔
      (n : ℝ)*((x : ℝ)+2*(y : ℝ)*Real.cos θ)^2 =
        4*(m : ℝ)*(1-Real.cos θ^2) := by
  let z := unitAt θ
  let c : ℂ := (Real.cos θ : ℂ)
  have hc : z^2+1 = 2*c*z := (doubled_cos θ).symm
  have he : Polynomial.aeval z (tipPolynomial n m x y) =
      z^2 * ((n : ℂ)*((x : ℂ)+2*(y : ℂ)*c)^2-4*(m : ℂ)*(1-c^2)) := by
    simp only [tipPolynomial, map_add, map_mul, map_pow, map_sub, map_one,
      map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
    push_cast
    rw [hc]
    ring
  change Polynomial.aeval z _ = 0 ↔ _
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  rw [he, mul_eq_zero, or_iff_right (pow_ne_zero 2 hz), sub_eq_zero]
  dsimp only [c]
  norm_cast

private theorem primitive_unitAt (n j : ℕ) (hn : 0 < n) (hj : j.Coprime (2*n)) :
    IsPrimitiveRoot (unitAt ((j : ℝ)*(Real.pi/(n : ℝ)))) (2*n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have arg : (((j : ℝ)*(Real.pi/(n : ℝ)) : ℝ) : ℂ)*Complex.I =
      2*(Real.pi : ℂ)*Complex.I*((j : ℂ)/((2*n : ℕ) : ℂ)) := by
    push_cast
    field_simp [hn']
  unfold unitAt
  rw [arg]
  exact Complex.isPrimitiveRoot_exp_of_coprime j (2*n) (by omega) hj

theorem conjugate_zero {n : ℕ} {z w : ℂ} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) (P : Polynomial ℚ)
    (h : Polynomial.aeval z P = 0) : Polynomial.aeval w P = 0 := by
  have d := minpoly.dvd ℚ z h
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hz hn,
    Polynomial.cyclotomic_eq_minpoly_rat hw hn] at d
  obtain ⟨q, rfl⟩ := d
  rw [map_mul, minpoly.aeval, zero_mul]

private theorem tip_counts_impossible (n m : ℕ) (x y : ℤ) (hn : AllowedOrder n)
    (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (n : ℝ)*((x : ℝ)+2*(y : ℝ)*Real.cos (Real.pi/(n : ℝ)))^2 ≠
      4*(m : ℝ)*(1-Real.cos (Real.pi/(n : ℝ))^2) := by
  intro eq
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hn.1
  let θ := Real.pi/(n : ℝ)
  obtain ⟨j, hj₁, hj₂, hcop⟩ := interior_unit n hn
  have z₁ : IsPrimitiveRoot (unitAt θ) (2*n) := by
    simpa only [Nat.cast_one, one_mul] using
      primitive_unitAt n 1 hn0 (Nat.coprime_one_left _)
  have hj := conjugate_zero (by omega : 0 < 2*n) z₁ (primitive_unitAt n j hn0 hcop)
    (tipPolynomial n m x y) ((tipPolynomial_zero n m x y θ).mpr eq)
  have ej := (tipPolynomial_zero n m x y _).mp hj
  have nr : 0 < (n : ℝ) := by exact_mod_cast hn0
  have θpos : 0 < θ := div_pos Real.pi_pos nr
  have scale : (n : ℝ)*θ = Real.pi := by
    dsimp [θ]; field_simp [nr.ne']
  have j₁ : 1 < (j : ℝ) := by exact_mod_cast hj₁
  have j₂ : (j : ℝ)+1 < n := by exact_mod_cast hj₂
  have lo : θ < (j : ℝ)*θ := by nlinarith [mul_pos (sub_pos.mpr j₁) θpos]
  have hi : (j : ℝ)*θ < Real.pi-θ := by
    nlinarith [mul_pos (sub_pos.mpr j₂) θpos]
  have hcos₁ := Real.cos_lt_cos_of_nonneg_of_le_pi θpos.le
    (show (j : ℝ)*θ ≤ Real.pi by linarith) lo
  have hcos₂ := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ (j : ℝ)*θ by positivity) (show Real.pi-θ ≤ Real.pi by linarith) hi
  rw [Real.cos_pi_sub] at hcos₂
  let c := Real.cos θ
  let d := Real.cos ((j : ℝ)*θ)
  have coeff : 0 < (n : ℝ)*(y : ℝ)^2 + (m : ℝ) := by positivity
  have linear : 0 ≤ (n : ℝ)*(x : ℝ)*(y : ℝ) := by positivity
  have gap : 0 < (c-d)*(((n : ℝ)*(y : ℝ)^2 + (m : ℝ))*(c+d) +
      (n : ℝ)*(x : ℝ)*(y : ℝ)) := by
    have h₁ : 0 < c-d := sub_pos.mpr hcos₁
    have h₂ : 0 < c+d := by dsimp [c,d]; linarith
    exact mul_pos h₁ (add_pos_of_pos_of_nonneg (mul_pos coeff h₂) linear)
  change (n : ℝ)*((x : ℝ)+2*(y : ℝ)*c)^2 = 4*(m : ℝ)*(1-c^2) at eq
  change (n : ℝ)*((x : ℝ)+2*(y : ℝ)*d)^2 = 4*(m : ℝ)*(1-d^2) at ej
  nlinarith only [gap,eq,ej]

/-- A regular polygon of an allowed order cannot be tiled by congruent copies
of the triangle with angles π/n, π/n and π-2π/n. -/
theorem tipShapeImpossible (n : ℕ) (hn : AllowedOrder n) :
    ¬ Realizes n (tipAngles n) := by
  rintro ⟨t,ht,hperm,tiles⟩
  let k := tipKey n
  have perm : t.angles.Perm k.angles := by rwa [tipKey_angles n hn.1]
  obtain ⟨u,v,w,hu,hv,hw,_,ch⟩ := firstSide_counts k hn.1 t ht perm tiles
  obtain ⟨m,hm,ar⟩ := tiles_sine_area k hn.1 t ht perm tiles
  let θ := Real.pi/(n : ℝ)
  have nr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hn.1; omega)
  have φ : Real.pi*((n-2 : ℕ) : ℝ)/(n : ℝ) = Real.pi-2*θ := by
    rw [Nat.cast_sub (show 2 ≤ n by have := hn.1; omega)]
    dsimp [θ]
    push_cast
    field_simp [nr.ne'] <;> ring
  have dbl : 2*Real.pi/(n : ℝ) = 2*θ := by dsimp [θ]; ring
  dsimp only [k,tipKey] at ar ch
  simp only [Nat.cast_one,mul_one,φ,dbl,Real.sin_pi_sub] at ar ch
  change (m : ℝ)*t.sineScale^2*Real.sin θ*Real.sin θ*Real.sin (2*θ) =
    (n : ℝ)*Real.sin (2*θ) at ar
  have h₃ : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn.1)
  have spos : 0 < Real.sin (2*θ) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity)
    dsimp [θ]; rw [← mul_div_assoc]
    exact (div_lt_iff₀ nr).mpr (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h₃)])
  have area : (m : ℝ)*t.sineScale^2*Real.sin θ^2 = n := by
    rw [mul_assoc ((m : ℝ)*t.sineScale^2) (Real.sin θ), ← sq] at ar
    exact mul_right_cancel₀ spos.ne' ar
  change (t.sineScale*((u : ℝ)*Real.sin θ+(v : ℝ)*Real.sin θ+
    (w : ℝ)*Real.sin (2*θ)))^2 = 2*(1-Real.cos (2*θ)) at ch
  rw [Real.sin_two_mul,Real.cos_two_mul_eq_one_sub] at ch
  apply tip_counts_impossible n m (u+v) w hn hm (by omega) hw
  change (n : ℝ)*(((u+v : ℤ) : ℝ)+2*(w : ℝ)*Real.cos θ)^2 =
    4*(m : ℝ)*(1-Real.cos θ^2)
  push_cast
  calc
    _ = (m : ℝ)*(t.sineScale*((u : ℝ)*Real.sin θ+(v : ℝ)*Real.sin θ+
        (w : ℝ)*(2*Real.sin θ*Real.cos θ)))^2 := by
      rw [← area]; ring
    _ = _ := by
      rw [ch]
      have htrig : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [htrig]
      ring

end RegularPolygonTiling
