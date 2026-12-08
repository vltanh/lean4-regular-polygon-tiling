module

public import RegularPolygonTiling.Geometry

@[expose] public section

noncomputable section

namespace RegularPolygonTiling

private theorem sqdist_swap (p q : Point) : squaredDistance p q = squaredDistance q p := by
  unfold squaredDistance
  ring

/-- The coordinate definition of an angle obeys the Euclidean law of cosines.
Positive incident side lengths and the range [0,π] pick the correct inverse cosine. -/
private theorem angle_of_cosine_law (p a b : Point) (A B C θ : ℝ)
    (ha : 0 < A) (hb : 0 < B)
    (ea : squaredDistance p a = A^2) (eb : squaredDistance p b = B^2)
    (ec : squaredDistance a b = C^2) (law : A^2+B^2-C^2 = 2*A*B*Real.cos θ)
    (lo : 0 ≤ θ) (hi : θ ≤ Real.pi) : angleAt p a b = θ / Real.pi := by
  have polarization :
      2 * ((a.1-p.1)*(b.1-p.1) + (a.2-p.2)*(b.2-p.2)) =
        squaredDistance p a + squaredDistance p b - squaredDistance a b := by
    unfold squaredDistance
    ring
  rw [ea, eb, ec, law] at polarization
  unfold angleAt
  rw [ea, eb, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
  have quotient :
      ((a.1-p.1)*(b.1-p.1) + (a.2-p.2)*(b.2-p.2)) / (A*B) = Real.cos θ := by
    apply (div_eq_iff (mul_pos ha hb).ne').2
    linear_combination polarization / 2
  rw [quotient, Real.arccos_cos lo hi]

private theorem angle_data (t : ℝ) (ht : 0 < t) (hu : t < Real.pi / 2) :
    let o : Point := (0, 0)
    let a : Point := (1, 0)
    let b : Point := (Real.cos (2*t), Real.sin (2*t))
    let m : Point := ((1 + b.1)/2, b.2/2)
    (angleAt o a b = (2*t)/Real.pi ∧
      angleAt a b o = (Real.pi/2-t)/Real.pi ∧
      angleAt b o a = (Real.pi/2-t)/Real.pi) ∧
    (angleAt o a m = t/Real.pi ∧
      angleAt a m o = (Real.pi/2-t)/Real.pi ∧
      angleAt m o a = (Real.pi/2)/Real.pi) := by
  let o : Point := (0, 0)
  let a : Point := (1, 0)
  let b : Point := (Real.cos (2*t), Real.sin (2*t))
  let m : Point := ((1 + b.1)/2, b.2/2)
  let s := Real.sin t
  let c := Real.cos t
  have P := Real.pi_pos
  have ss : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have cc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu⟩
  have unit : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq t
  have double : Real.cos (2*t) = 2*c^2-1 := Real.cos_two_mul t
  have ca : squaredDistance o a = (1 : ℝ)^2 := by norm_num [o, a, squaredDistance]
  have cb : squaredDistance o b = (1 : ℝ)^2 := by
    dsimp [squaredDistance, o, b]
    nlinarith only [Real.sin_sq_add_cos_sq (2*t)]
  have ab : squaredDistance a b = (2*s)^2 := by
    have chord : squaredDistance a b = 2*(1-Real.cos (2*t)) := by
      dsimp [squaredDistance, a, b]
      nlinarith only [Real.sin_sq_add_cos_sq (2*t)]
    rw [chord, double]
    nlinarith only [unit]
  have am : squaredDistance a m = s^2 := by
    have quarter : 4*squaredDistance a m = squaredDistance a b := by
      dsimp [squaredDistance, a, b, m]
      ring
    rw [ab] at quarter
    nlinarith only [quarter]
  have om : squaredDistance o m = c^2 := by
    have med : 4*squaredDistance o m =
        2*squaredDistance o a + 2*squaredDistance o b - squaredDistance a b := by
      dsimp [squaredDistance, o, a, b, m]
      ring
    rw [ca, cb, ab] at med
    nlinarith only [unit, med]
  have symmD {x y : Point} {v : ℝ} (e : squaredDistance x y = v) :
      squaredDistance y x = v := (sqdist_swap y x).trans e
  have hOne : (0 : ℝ) < 1 := by norm_num
  have hSide : 0 < 2*s := by positivity
  have baseCos : Real.cos (Real.pi/2-t) = s := Real.cos_pi_div_two_sub t
  change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · apply angle_of_cosine_law o a b 1 1 (2*s) (2*t) hOne hOne ca cb ab
      · rw [double]; nlinarith only [unit]
      · linarith
      · linarith
    · apply angle_of_cosine_law a b o (2*s) 1 1 _ hSide hOne ab (symmD ca) (symmD cb)
      · rw [baseCos]; ring
      · linarith
      · linarith
    · apply angle_of_cosine_law b o a 1 (2*s) 1 _ hOne hSide (symmD cb) (symmD ab) ca
      · rw [baseCos]; ring
      · linarith
      · linarith
  · refine ⟨?_, ?_, ?_⟩
    · apply angle_of_cosine_law o a m 1 c s t hOne cc ca om am
      · change 1^2+c^2-s^2 = 2*1*c*c
        nlinarith only [unit]
      · linarith
      · linarith
    · apply angle_of_cosine_law a m o s 1 c _ ss hOne am (symmD ca) (symmD om)
      · rw [baseCos]; nlinarith only [unit]
      · linarith
      · linarith
    · apply angle_of_cosine_law m o a c s 1 _ cc ss (symmD om) (symmD am) ca
      · rw [Real.cos_pi_div_two]; nlinarith only [unit]
      · linarith
      · linarith

/-- For every regular polygon with at least three vertices, the two Cartesian
prototypes have respectively the angles of a full sector and its bisected half. -/
theorem sector_and_half_angles (n : ℕ) (hn : 3 ≤ n) :
    (sectorPrototype n).angles.Perm (central n) ∧
    (halfSectorPrototype n).angles.Perm (halfCentral n) := by
  have hn' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
  have npos : 0 < (n : ℝ) := by linarith
  let t := Real.pi / (n : ℝ)
  have tpos : 0 < t := div_pos Real.pi_pos npos
  have upper : t < Real.pi / 2 := by
    apply (div_lt_iff₀ npos).2
    nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hn')]
  have d : 2*Real.pi/(n : ℝ) = 2*t := by dsimp [t]; ring
  have v₀ : (2*t)/Real.pi = 2/(n : ℝ) := by
    dsimp [t]; field_simp [npos.ne', Real.pi_ne_zero] <;> ring
  have v₁ : (Real.pi/2-t)/Real.pi = 1/2-1/(n : ℝ) := by
    dsimp [t]; field_simp [npos.ne', Real.pi_ne_zero] <;> ring
  have v₂ : t/Real.pi = 1/(n : ℝ) := by
    dsimp [t]; field_simp [npos.ne', Real.pi_ne_zero] <;> ring
  have v₃ : (Real.pi/2)/Real.pi = 1/2 := by field_simp [Real.pi_ne_zero] <;> ring
  obtain ⟨⟨f₀,f₁,f₂⟩,⟨h₀,h₁,h₂⟩⟩ := angle_data t tpos upper
  constructor
  · simp only [Triangle.angles, sectorPrototype, central, d, f₀, f₁, f₂, v₀, v₁]
    let x := 2 / (n : ℝ)
    let y := 1/2 - 1/(n : ℝ)
    change [x,y,y].Perm [y,y,x]
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · simp only [Triangle.angles, halfSectorPrototype, halfCentral, d, h₀, h₁, h₂, v₁, v₂, v₃]
    exact List.Perm.swap _ _ _

theorem sectorPrototype_angles (n : ℕ) (hn : AllowedOrder n) :
    (sectorPrototype n).angles.Perm (central n) := (sector_and_half_angles n hn.1).1

theorem halfSectorPrototype_angles (n : ℕ) (hn : AllowedOrder n) :
    (halfSectorPrototype n).angles.Perm (halfCentral n) := (sector_and_half_angles n hn.1).2

end RegularPolygonTiling
