module

public import RegularPolygonTiling.TrigonometricArea
public import RegularPolygonTiling.FirstPolygonSide
public import RegularPolygonTiling.PolygonArea
public import RegularPolygonTiling.PublishedReduction

@[expose] public section

noncomputable section
namespace RegularPolygonTiling
namespace Area

/-- The contributions of complementary exponents at the j-th power of the
standard primitive root. The periodicity identities apply even when j ≥ D. -/
private theorem power_values {D i : ℕ} (hD : 0 < D) (hi : i ≤ D) (j : ℕ) :
    sine D i ((root D)^j) = (2 * Complex.I) * (Real.sin ((j : ℝ) * phase D i) : ℂ) ∧
    2 + ((root D)^j)^i + ((root D)^j)^(D-i) =
      2 * (1 + (Real.cos ((j : ℝ) * phase D i) : ℂ)) := by
  have phase_mul (a : ℕ) : phase D (j*a) = (j : ℝ) * phase D a := by
    unfold phase
    push_cast
    ring
  have posPower : ((root D)^j)^i = (Real.cos ((j : ℝ) * phase D i) : ℂ) +
      (Real.sin ((j : ℝ) * phase D i) : ℂ) * Complex.I := by
    rw [← pow_mul, root_pow, phase_mul]
  have negPower : ((root D)^j)^(D-i) = (Real.cos ((j : ℝ) * phase D i) : ℂ) -
      (Real.sin ((j : ℝ) * phase D i) : ℂ) * Complex.I := by
    rw [← pow_mul, root_pow, phase_mul, phase_sub hD hi, mul_sub,
      Real.cos_nat_mul_two_pi_sub, Real.sin_nat_mul_two_pi_sub, Complex.ofReal_neg]
    ring
  constructor
  · rw [sine, posPower, negPower]
    ring
  · rw [posPower, negPower]
    ring

/-- The real difference between the sides of the area equation after
multiplying all four angles by the integer j. -/
private def residual (k : Key) (m : ℕ) (u v w : ℤ) (j : ℕ) : ℝ :=
  let x := 2 * Real.pi * (j : ℝ) / (k.sides : ℝ)
  let s := fun p : ℕ => Real.sin (Real.pi * (j : ℝ) * (p : ℝ) / (k.denominator : ℝ))
  2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c -
    (k.sides : ℝ) * (1 + Real.cos x) * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c)^2

private theorem scalar_at_power (k : Key) (hn : 0 < k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a + k.b + k.c = k.denominator)
    (m : ℕ) (u v w : ℤ) (j : ℕ) :
    scalar k m u v w ((root (order k))^j) = 8 * (residual k m u v w j : ℂ) := by
  obtain ⟨ha, hab, hbc, hsum⟩ := key
  have hd : 0 < k.denominator := by omega
  have hD : 0 < order k := Nat.lcm_pos hn (by omega)
  have n0 : (k.sides : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have d0 : (k.denominator : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have D0 : (order k : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hnDiv : k.sides ∣ order k := Nat.dvd_lcm_left _ _
  have hdDiv : 2*k.denominator ∣ order k := Nat.dvd_lcm_right _ _
  let x := 2 * Real.pi * (j : ℝ) / (k.sides : ℝ)
  let s := fun p : ℕ => Real.sin (Real.pi * (j : ℝ) * (p : ℝ) / (k.denominator : ℝ))
  have central : (j : ℝ) * phase (order k) (order k / k.sides) = x := by
    have hm : ((order k / k.sides : ℕ) : ℝ) * (k.sides : ℝ) = (order k : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hnDiv
    unfold phase x
    field_simp [D0, n0] <;> linear_combination (2 * Real.pi * (j : ℝ)) * hm
  have corner (p : ℕ) (hp : p ≤ k.denominator) :
      sine (order k) (index k p) ((root (order k))^j) = (2 * Complex.I) * (s p : ℂ) := by
    have hdiv := Nat.dvd_mul_right_of_dvd hdDiv p
    have bound : index k p ≤ order k :=
      (Nat.div_le_iff_le_mul_of_dvd (by omega : 2*k.denominator ≠ 0) hdiv).mpr
        (Nat.mul_le_mul_left _ (by omega))
    have hm : (index k p : ℝ) * (2*(k.denominator : ℝ)) = (order k : ℝ)*(p : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    have he : (j : ℝ) * phase (order k) (index k p) =
        Real.pi * (j : ℝ) * (p : ℝ) / (k.denominator : ℝ) := by
      unfold phase
      field_simp [D0, d0] <;> linear_combination (Real.pi * (j : ℝ)) * hm
    rw [(power_values hD bound j).1, he]
  obtain ⟨sn, cs⟩ := power_values hD (Nat.div_le_self (order k) k.sides) j
  rw [central] at sn cs
  unfold scalar
  rw [cs, sn, corner k.a (by omega), corner k.b (by omega), corner k.c (by omega)]
  let K : ℂ := 2 * Complex.I
  let L : ℂ := (u : ℂ)*(s k.a : ℂ) + (v : ℂ)*(s k.b : ℂ) + (w : ℂ)*(s k.c : ℂ)
  have h₂ : K^2 = -4 := by unfold K; rw [mul_pow, Complex.I_sq] <;> norm_num
  have h₄ : K^4 = 16 := by calc
    K^4 = (K^2)^2 := by ring
    _ = 16 := by rw [h₂] <;> norm_num
  calc
    _ = K^4 * (m : ℂ) * (Real.sin x : ℂ) * (s k.a : ℂ) * (s k.b : ℂ) * (s k.c : ℂ) +
        K^2 * 2 * (k.sides : ℂ) * (1 + (Real.cos x : ℂ)) * L^2 := by
      dsimp only [K, L]
      ring
    _ = 8 * (residual k m u v w j : ℂ) := by
      rw [h₄, h₂]
      dsimp only [residual, x, s, L]
      push_cast
      ring

/-- The cleared equation holds at a primitive root for every normalized
rational triangle satisfying the actual boundary and area identities. -/
theorem cyclotomic_of_side_area (k : Key) (hn : 0 < k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c = k.denominator)
    (u v w : ℤ) (h : SideAndAreaData k u v w) : CyclotomicIdentity k u v w := by
  obtain ⟨m, _, he⟩ := positive_trigonometric_of_side_area k u v w h
  have h1 : residual k m u v w 1 = 0 := by simpa [residual] using sub_eq_zero.mpr he
  have hd : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
  refine ⟨m,root (order k),Complex.isPrimitiveRoot_exp _ (Nat.lcm_pos hn (by omega : 0 < 2*k.denominator)).ne',?_⟩
  simpa [h1] using scalar_at_power k hn key m u v w 1

/-- The tile count survives conjugation as a strictly positive integer. -/
theorem conjugate_sign_of_side_area (k : Key) (hn : 0 < k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a + k.b + k.c = k.denominator)
    (u v w : ℤ) (h : SideAndAreaData k u v w) (j : ℕ) (hj : Nat.Coprime j (order k)) :
    0 ≤ Real.sin (2*Real.pi*(j : ℝ)/k.sides) *
      Real.sin (Real.pi*(j : ℝ)*k.a/k.denominator) *
      Real.sin (Real.pi*(j : ℝ)*k.b/k.denominator) *
      Real.sin (Real.pi*(j : ℝ)*k.c/k.denominator) := by
  obtain ⟨m, hm, he⟩ := positive_trigonometric_of_side_area k u v w h
  have h1 : residual k m u v w 1 = 0 := by
    simpa [residual] using sub_eq_zero.mpr he
  have hz0 : scalar k m u v w (root (order k)) = 0 := by
    simpa [h1] using scalar_at_power k hn key m u v w 1
  obtain ⟨ha, hab, hbc, hsum⟩ := key
  have hD : 0 < order k := Nat.lcm_pos hn (by omega)
  have primitive : IsPrimitiveRoot (root (order k)) (order k) :=
    Complex.isPrimitiveRoot_exp _ hD.ne'
  have hzj := scalar_conjugate hD primitive (primitive.pow_of_coprime j hj) hz0
  rw [scalar_at_power k hn ⟨ha, hab, hbc, hsum⟩ m u v w j] at hzj
  have hz : residual k m u v w j = 0 := by
    have e := (mul_eq_zero.mp hzj).resolve_left (by norm_num)
    exact_mod_cast e
  let x := 2 * Real.pi * (j : ℝ) / (k.sides : ℝ)
  let s := fun p : ℕ => Real.sin (Real.pi * (j : ℝ) * (p : ℝ) / (k.denominator : ℝ))
  let L := (u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c
  change 2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c -
    (k.sides : ℝ) * (1 + Real.cos x) * L^2 = 0 at hz
  have hcos : 0 ≤ 1 + Real.cos x := by linarith [Real.neg_one_le_cos x]
  have hmul : 0 ≤ (2 * (m : ℝ)) * (Real.sin x * s k.a * s k.b * s k.c) := calc
    0 ≤ (k.sides : ℝ) * (1 + Real.cos x) * L^2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hcos) (sq_nonneg _)
    _ = _ := by linear_combination -hz
  exact nonneg_of_mul_nonneg_right hmul (by positivity)

end Area

/-- For a congruent dissection with rational angles, every primitive conjugate
of the polygon sine times the three tile sines is nonnegative. -/
theorem area_conjugate_sign (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a + k.b + k.c = k.denominator)
    (j : ℕ) (hj : Nat.Coprime j (Area.order k)) :
    0 ≤ Real.sin (2*Real.pi*(j : ℝ)/k.sides) *
      Real.sin (Real.pi*(j : ℝ)*k.a/k.denominator) *
      Real.sin (Real.pi*(j : ℝ)*k.b/k.denominator) *
      Real.sin (Real.pi*(j : ℝ)*k.c/k.denominator) := by
  have tiles : Tiles k.sides d.prototype :=
    ⟨d.count, d.positive, d.pieces, d.congruent, d.disjoint, d.covers⟩
  have perm : d.prototype.angles.Perm k.angles := by rw [d.angles]
  obtain ⟨u, v, w, _, _, _, _, chord⟩ := firstSide_counts k hn d.prototype d.nd perm tiles
  obtain ⟨m, hm, area⟩ := tiles_sine_area k hn d.prototype d.nd perm tiles
  exact Area.conjugate_sign_of_side_area k (by omega) key u v w
    ⟨m, d.prototype.sineScale, hm, (d.prototype.sineScale_spec d.nd).1, chord, area⟩ j hj

end RegularPolygonTiling
