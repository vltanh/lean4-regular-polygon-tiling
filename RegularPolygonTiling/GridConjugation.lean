module

public import RegularPolygonTiling.TrigonometricArea

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.CornerArithmetic
open Polynomial IntermediateField
open scoped IntermediateField

/-- Coordinatewise extension of a field automorphism. Normalising by the
image of 1 means an arbitrary Hamel basis can be used. -/
theorem extend_scalar_twist (K : IntermediateField ℚ ℝ) (σ : K ≃ₐ[ℚ] K) :
    ∃ f : ℝ ≃+ ℝ, f 1=1 ∧ ∀ (a : K) (r : ℝ), f ((a : ℝ)*r)=(σ a : ℝ)*f r := by
  classical
  let b := Module.Basis.ofVectorSpace K ℝ
  let send (s : K ≃ₐ[ℚ] K) (r : ℝ) :=
    b.repr.symm (Finsupp.mapRange s (map_zero s) (b.repr r))
  have atCoord (s : K ≃ₐ[ℚ] K) (r : ℝ) (i) : b.repr (send s r) i=s (b.repr r i) := by
    simp [send]
  have cancel (s : K ≃ₐ[ℚ] K) (r : ℝ) : send s.symm (send s r)=r := by
    apply b.repr.injective
    ext i
    rw [atCoord,atCoord,AlgEquiv.symm_apply_apply]
  have additive (s : K ≃ₐ[ℚ] K) (r t : ℝ) : send s (r+t)=send s r+send s t := by
    apply b.repr.injective
    ext i
    simp [atCoord]
  have scalar (a : K) (r : ℝ) : send σ ((a : ℝ)*r)=(σ a : ℝ)*send σ r := by
    change send σ (a • r)=σ a • send σ r
    apply b.repr.injective
    ext i
    simp [atCoord]
  let S : ℝ ≃+ ℝ := {
    toFun := send σ
    invFun := send σ.symm
    left_inv := cancel σ
    right_inv := by intro t; simpa using cancel σ.symm t
    map_add' := additive σ }
  have n : S 1≠0 := fun h => one_ne_zero (S.injective (h.trans S.map_zero.symm))
  let f : ℝ ≃+ ℝ := {
    toFun := fun r => S r/S 1
    invFun := fun t => S.symm (t*S 1)
    left_inv := by intro r; simp [n]
    right_inv := by intro t; simp [n]
    map_add' := by intro u v; simp [add_div] }
  refine ⟨f,div_self n,fun a r => ?_⟩
  change send σ ((a:ℝ)*r)/S 1=(σ a : ℝ)*(send σ r/S 1)
  rw [scalar]; ring

def gridStep (m : ℕ) : ℝ := 2*Real.pi/(m : ℝ)

private def traceHalf {K : Type*} [Field K] (x : K) := (x+x⁻¹)/2

private theorem cos_lift (m d : ℕ) :
    traceHalf ((Area.root m)^d)=(Real.cos ((d:ℝ)*gridStep m) : ℂ) := by
  let t := (d:ℝ)*gridStep m
  have ang : Area.phase m d=t := by dsimp [Area.phase,t,gridStep]; ring
  have exp := Area.root_pow m d
  rw [ang] at exp
  let c : ℂ := Real.cos t
  let s : ℂ := Real.sin t
  have unit : s^2+c^2=1 := by
    dsimp [s,c]
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have inv : (c+s*Complex.I)⁻¹=c-s*Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    calc
      _ = c^2-s^2*Complex.I^2 := by ring
      _ = 1 := by rw [Complex.I_sq]; linear_combination unit
  unfold traceHalf
  rw [exp]
  change (c+s*Complex.I+(c+s*Complex.I)⁻¹)/2=c
  rw [inv]; ring

private theorem grid_minpoly {m j : ℕ} (hm : 0 < m) (hj : j.Coprime m) :
    minpoly ℚ (Real.cos (gridStep m)) = minpoly ℚ (Real.cos ((j:ℝ)*gridStep m)) := by
  let z := Area.root m
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  have pz : IsAlgebraic ℚ z := ((hz.isIntegral hm).tower_top (A := ℚ)).isAlgebraic
  have same : minpoly ℚ z=minpoly ℚ (z^j) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz hm,
      ← Polynomial.cyclotomic_eq_minpoly_rat (hz.pow_of_coprime j hj) hm]
  let e := minpoly.algEquiv pz same
  let a := AdjoinSimple.gen ℚ z
  let b := AdjoinSimple.gen ℚ (z^j)
  have ab : e a=b := minpoly.algEquiv_apply pz same
  have trans : e (traceHalf a)=traceHalf b := by
    simp [traceHalf,ab,map_ofNat e 2]
  let h : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have x : ((ℚ⟮z⟯).val (traceHalf a))=h (Real.cos (gridStep m)) := by
    rw [traceHalf,map_div₀,map_add,map_inv₀,map_ofNat]
    change (z + z⁻¹) / 2 = (Real.cos (gridStep m) : ℂ)
    simpa only [z,traceHalf,pow_one,Nat.cast_one,one_mul] using cos_lift m 1
  have y : ((ℚ⟮z^j⟯).val (traceHalf b))=h (Real.cos ((j:ℝ)*gridStep m)) := by
    rw [traceHalf,map_div₀,map_add,map_inv₀,map_ofNat]
    exact cos_lift m j
  calc
    _ = minpoly ℚ (h (Real.cos (gridStep m))) := (minpoly.algHom_eq h h.injective _).symm
    _ = minpoly ℚ (traceHalf a) := by rw [← x,minpoly.algHom_eq _ (ℚ⟮z⟯).val.injective]
    _ = minpoly ℚ (traceHalf b) := by rw [← trans,minpoly.algEquiv_eq]
    _ = minpoly ℚ (h (Real.cos ((j:ℝ)*gridStep m))) := by rw [← y,minpoly.algHom_eq _ (ℚ⟮z^j⟯).val.injective]
    _ = _ := minpoly.algHom_eq h h.injective _

private theorem cos_aeval (x : ℝ) (k : ℤ) :
    aeval (Real.cos x) (Chebyshev.T ℚ k)=Real.cos ((k:ℝ)*x) := by
  rw [Chebyshev.aeval_T,Chebyshev.T_real_cos]

/-- The real cyclotomic automorphism and the images of every integer grid
direction. The sine factor accounts for the action on the fourth root of unity. -/
theorem grid_coordinate_twist {m j : ℕ} (hm : 0 < m) (four : 4 ∣ m) (unit : j.Coprime m) :
    ∃ F : ℝ ≃+ ℝ, F 1=1 ∧
      (∀ (t : ℤ) (r : ℝ), F (r*Real.cos ((t:ℝ)*gridStep m))=
        F r*Real.cos ((j:ℝ)*(t:ℝ)*gridStep m)) ∧
      (∀ (t : ℤ) (r : ℝ), F (r*Real.sin ((t:ℝ)*gridStep m))=
        F r*Real.sin ((j:ℝ)*Real.pi/2)*Real.sin ((j:ℝ)*(t:ℝ)*gridStep m)) := by
  classical
  let x := Real.cos (gridStep m)
  let y := Real.cos ((j:ℝ)*gridStep m)
  let K := ℚ⟮x⟯
  let H := ℚ⟮y⟯
  let X₀ := AdjoinSimple.gen ℚ x
  let Y₀ := AdjoinSimple.gen ℚ y
  have ax : IsAlgebraic ℚ x := by
    letI : IsScalarTower ℤ ℚ ℝ := IsScalarTower.of_algebraMap_eq fun n =>
      (map_intCast (algebraMap ℚ ℝ) n).symm
    have integral : IsIntegral ℚ (2 * Real.cos (((2 / (m : ℚ)) : ℚ) * Real.pi)) :=
      (Real.isIntegral_two_mul_cos_rat_mul_pi _).tower_top
    have arg : ((2 / (m : ℚ) : ℚ) : ℝ) * Real.pi = gridStep m := by
      push_cast
      unfold gridStep
      ring
    rw [arg] at integral
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0))
      (by simpa using isAlgebraic_algebraMap (A := ℝ) (2 : ℚ)) integral.isAlgebraic
  let e : K ≃ₐ[ℚ] H := minpoly.algEquiv ax (grid_minpoly hm unit)
  have eg : e X₀=Y₀ := minpoly.algEquiv_apply ax _
  have imb : H ≤ K := by
    apply adjoin_simple_le_iff.mpr
    let c : K := aeval X₀ (Chebyshev.T ℚ (j:ℤ))
    have ev : (c : ℝ)=y := by
      change K.val (aeval X₀ _) = _
      rw [← Polynomial.aeval_algHom_apply]
      simpa [y,X₀,x] using cos_aeval (gridStep m) (j:ℤ)
    exact ev ▸ c.property
  letI : FiniteDimensional ℚ K := adjoin.finiteDimensional ax.isIntegral
  have fields : H=K := IntermediateField.eq_of_le_of_finrank_le imb e.toLinearEquiv.finrank_eq.le
  let σ := e.trans (IntermediateField.equivOfEq fields)
  have generator : (σ X₀ : ℝ)=y := by change ((e X₀ : H) : ℝ)=y; rw [eg]; rfl
  obtain ⟨F,F1,scale⟩ := extend_scalar_twist K σ
  have trig (t : ℤ) (r : ℝ) : F (r*Real.cos ((t:ℝ)*gridStep m))=
      F r*Real.cos ((j:ℝ)*(t:ℝ)*gridStep m) := by
    let a : K := aeval X₀ (Chebyshev.T ℚ t)
    have ev : (a : ℝ)=Real.cos ((t:ℝ)*gridStep m) := by
      change K.val (aeval X₀ _) = _
      rw [← Polynomial.aeval_algHom_apply]
      exact cos_aeval _ _
    have img : (σ a : ℝ)=Real.cos ((j:ℝ)*(t:ℝ)*gridStep m) := by
      change K.val (σ.toAlgHom (aeval X₀ _)) = _
      rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply]
      change aeval (↑(σ X₀) : ℝ) _ = _
      rw [generator]
      rw [show (j:ℝ)*(t:ℝ)*gridStep m=(t:ℝ)*((j:ℝ)*gridStep m) by ring]
      exact cos_aeval _ _
    rw [← ev, mul_comm r, scale, img, mul_comm]
  refine ⟨F,F1,trig,fun t r => ?_⟩
  obtain ⟨k,hk⟩ := four
  have quarter : (k:ℝ)*gridStep m=Real.pi/2 := by
    dsimp [gridStep]
    have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have eq : (m:ℝ)=4*(k:ℝ) := by exact_mod_cast hk
    field_simp [nz]
    rw [eq]
    ring
  have odd : j%2=1 := by
    have co := Nat.Coprime.of_dvd_right (show 2∣m by omega) unit
    by_contra! z
    have two : 2∣j := by omega
    have bad := Nat.eq_one_of_dvd_coprimes co two (dvd_refl 2)
    omega
  have jtwo : (j:ℝ)=2*(↑(j/2):ℝ)+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
  have cz : Real.cos ((j:ℝ)*Real.pi/2)=0 := by
    rw [show (j:ℝ)*Real.pi/2=(↑(j/2):ℝ)*Real.pi+Real.pi/2 by rw [jtwo]; ring,
      Real.cos_add,Real.cos_pi_div_two,Real.sin_nat_mul_pi]; ring
  have left : (((k:ℤ)-t:ℤ):ℝ)*gridStep m=Real.pi/2-(t:ℝ)*gridStep m := by push_cast; rw [sub_mul,quarter]
  have right : (j:ℝ)*(((k:ℤ)-t:ℤ):ℝ)*gridStep m=(j:ℝ)*Real.pi/2-(j:ℝ)*(t:ℝ)*gridStep m := by
    rw [mul_assoc,left]; ring
  have h := trig ((k:ℤ)-t) r
  rw [left,right,Real.cos_pi_div_two_sub,Real.cos_sub,cz] at h
  simpa [mul_assoc] using h

end RegularPolygonTiling.CornerArithmetic
