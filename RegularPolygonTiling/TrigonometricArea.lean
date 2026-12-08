module

public import RegularPolygonTiling.CyclotomicArea

@[expose] public section

namespace RegularPolygonTiling.Area

/-- The area and boundary-length equation for one polygon side. The three
triangle angles are the normalized entries of the key multiplied by π. -/
def TrigonometricIdentity (k : Key) (u v w : ℤ) : Prop :=
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun a : ℕ => Real.sin (Real.pi * (a : ℝ) / (k.denominator : ℝ))
  ∃ m : ℕ, 2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c =
    (k.sides : ℝ) * (1 + Real.cos x) * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c)^2

noncomputable def phase (d j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / (d : ℝ)

noncomputable def root (d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))

theorem root_pow (d j : ℕ) :
    (root d)^j = (Real.cos (phase d j) : ℂ) + (Real.sin (phase d j) : ℂ) * Complex.I := by
  rw [root, ← Complex.exp_nat_mul]
  have he : (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) =
      (phase d j : ℂ) * Complex.I := by
    unfold phase
    push_cast
    ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem phase_sub {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    phase d (d-j) = 2 * Real.pi - phase d j := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold phase
  rw [Nat.cast_sub hj]
  field_simp [hd'] <;> ring

private theorem sine_value {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    sine d j (root d) = (2 * Complex.I) * (Real.sin (phase d j) : ℂ) := by
  rw [sine, root_pow, root_pow, phase_sub hd hj, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  push_cast
  ring

private theorem cosine_value {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    2 + (root d)^j + (root d)^(d-j) = 2 * (1 + (Real.cos (phase d j) : ℂ)) := by
  rw [root_pow, root_pow, phase_sub hd hj, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  push_cast
  ring

private abbrev ExactIndex (k : Key) (p : ℕ) :=
  index k p ≤ order k ∧ index k p * (2*k.denominator) = order k * p

private abbrev ExactIndices (k : Key) :=
  0 < order k ∧ 0 < k.sides ∧ 0 < k.denominator ∧ order k / k.sides ≤ order k ∧
  order k / k.sides * k.sides = order k ∧ ExactIndex k k.a ∧ ExactIndex k k.b ∧ ExactIndex k k.c

private theorem records_exact :
    records.all (fun r => decide (ExactIndices r.key)) = true := by decide

/-- A single real area equation gives the complex scalar identity for the
standard primitive root. The finite arithmetic checks handle all 17 keys. -/
theorem cyclotomic_of_trigonometric (r : Record) (hr : r ∈ records) (u v w : ℤ)
    (h : TrigonometricIdentity r.key u v w) : CyclotomicIdentity r.key u v w := by
  let k := r.key
  have hex : ExactIndices k := of_decide_eq_true (List.all_eq_true.mp records_exact r hr)
  obtain ⟨hd, hn, hden, hj, hjmul, ha, hb, hc⟩ := hex
  have d0 : (order k : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have n0 : (k.sides : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have den0 : (k.denominator : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have central : phase (order k) (order k / k.sides) = 2 * Real.pi / (k.sides : ℝ) := by
    have hm : ((order k / k.sides : ℕ) : ℝ) * (k.sides : ℝ) = (order k : ℝ) := by
      exact_mod_cast hjmul
    unfold phase
    field_simp [d0, n0] <;> linear_combination (2*Real.pi) * hm
  have corner (p : ℕ) (hp : ExactIndex k p) :
      phase (order k) (index k p) = Real.pi * (p : ℝ) / (k.denominator : ℝ) := by
    have hm : (index k p : ℝ) * (2*(k.denominator : ℝ)) = (order k : ℝ)*(p : ℝ) := by
      exact_mod_cast hp.2
    unfold phase
    field_simp [d0, den0] <;> linear_combination Real.pi * hm
  obtain ⟨m, hm⟩ := h
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun p : ℕ => Real.sin (Real.pi * (p : ℝ) / (k.denominator : ℝ))
  let L : ℂ := (u : ℂ)*(s k.a : ℂ) + (v : ℂ)*(s k.b : ℂ) + (w : ℂ)*(s k.c : ℂ)
  have he : 2 * (m : ℂ) * (Real.sin x : ℂ) * (s k.a : ℂ) * (s k.b : ℂ) * (s k.c : ℂ) =
      (k.sides : ℂ)*(1 + (Real.cos x : ℂ))*L^2 := by
    change 2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c =
      (k.sides : ℝ)*(1 + Real.cos x)*((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c)^2 at hm
    dsimp only [L]
    exact_mod_cast hm
  refine ⟨m, root (order k), Complex.isPrimitiveRoot_exp _ hd.ne', ?_⟩
  change scalar k m u v w (root (order k)) = 0
  unfold scalar
  rw [cosine_value hd hj, sine_value hd hj, sine_value hd ha.1,
    sine_value hd hb.1, sine_value hd hc.1, central, corner _ ha, corner _ hb, corner _ hc]
  let K : ℂ := 2 * Complex.I
  have h₂ : K^2 = -4 := by unfold K; rw [mul_pow, Complex.I_sq] <;> norm_num
  have h₄ : K^4 = 16 := by calc
    K^4 = (K^2)^2 := by ring
    _ = 16 := by rw [h₂] <;> norm_num
  calc
    _ = K^4 * (m : ℂ) * (Real.sin x : ℂ) * (s k.a : ℂ) * (s k.b : ℂ) * (s k.c : ℂ) +
        K^2 * 2 * (k.sides : ℂ) * (1 + (Real.cos x : ℂ)) * L^2 := by
      dsimp only [K, x, s, L]
      ring
    _ = 0 := by rw [h₄, h₂]; linear_combination 8 * he

/-- Boundary and area formulas in a unit-circumradius polygon. The triangle
side lengths are a positive common scale times the sines of its three angles.
The first equality is the squared chord length; the second equates twice the
polygon area to twice the combined area of the congruent triangles. -/
def SideAndAreaData (k : Key) (u v w : ℤ) : Prop :=
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun a : ℕ => Real.sin (Real.pi * (a : ℝ) / (k.denominator : ℝ))
  ∃ (m : ℕ) (scale : ℝ), 0 < m ∧ 0 < scale ∧
    (scale * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c))^2 = 2*(1 - Real.cos x) ∧
    (m : ℝ)*scale^2*s k.a*s k.b*s k.c = (k.sides : ℝ)*Real.sin x

/-- Eliminating the positive side scale from the chord and area formulas
gives a single equation in the integer counts and the tile angles. -/
theorem positive_trigonometric_of_side_area (k : Key) (u v w : ℤ) (h : SideAndAreaData k u v w) :
    let x := 2 * Real.pi / (k.sides : ℝ)
    let s := fun p : ℕ => Real.sin (Real.pi * (p : ℝ) / (k.denominator : ℝ))
    ∃ m : ℕ, 0 < m ∧ 2 * (m : ℝ) * Real.sin x * s k.a * s k.b * s k.c =
      (k.sides : ℝ) * (1 + Real.cos x) * ((u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c)^2 := by
  let x := 2 * Real.pi / (k.sides : ℝ)
  let s := fun a : ℕ => Real.sin (Real.pi * (a : ℝ) / (k.denominator : ℝ))
  let L := (u : ℝ)*s k.a + (v : ℝ)*s k.b + (w : ℝ)*s k.c
  obtain ⟨m, scale, hm, hpos, chord, area⟩ := h
  change (scale*L)^2 = 2*(1 - Real.cos x) at chord
  change (m : ℝ)*scale^2*s k.a*s k.b*s k.c = (k.sides : ℝ)*Real.sin x at area
  refine ⟨m, hm, ?_⟩
  change 2*(m : ℝ)*Real.sin x*s k.a*s k.b*s k.c = (k.sides : ℝ)*(1 + Real.cos x)*L^2
  have hzero : scale^2 * (2*(m : ℝ)*Real.sin x*s k.a*s k.b*s k.c -
      (k.sides : ℝ)*(1 + Real.cos x)*L^2) = 0 := calc
    _ = 2*Real.sin x*((m : ℝ)*scale^2*s k.a*s k.b*s k.c) -
        (k.sides : ℝ)*(1 + Real.cos x)*(scale*L)^2 := by ring
    _ = 2*(k.sides : ℝ)*(Real.sin x^2 + Real.cos x^2 - 1) := by rw [area, chord]; ring
    _ = 0 := by rw [Real.sin_sq_add_cos_sq]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hpos.ne'))

theorem trigonometric_of_side_area (k : Key) (u v w : ℤ) (h : SideAndAreaData k u v w) :
    TrigonometricIdentity k u v w := by
  obtain ⟨m, _, he⟩ := positive_trigonometric_of_side_area k u v w h
  exact ⟨m, he⟩

end RegularPolygonTiling.Area
