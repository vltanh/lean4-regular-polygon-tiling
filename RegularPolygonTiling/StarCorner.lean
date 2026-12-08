module

public import RegularPolygonTiling.CornerWinding
public import RegularPolygonTiling.PolygonCornerAngle

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.CornerWinding
open Fan Set

private theorem star_residue (n j : ℕ) (np : 0 < n) (i : ℕ) :
    ray ((j:ℝ)*start n i)=ray (2*Real.pi*((j*i)%n:ℕ)/n) := by
  have nr : (n:ℝ)≠0 := by exact_mod_cast np.ne'
  have d : (j:ℝ)*i=(((j*i)%n:ℕ):ℝ)+(n:ℝ)*((j*i)/n:ℕ) := by exact_mod_cast (Nat.mod_add_div (j*i) n).symm
  have eq : (j:ℝ)*start n i=2*Real.pi*((j*i)%n:ℕ)/n+(((j*i)/n:ℕ):ℝ)*(2*Real.pi) := by
    dsimp [start,halfStep]; field_simp [nr]
    nlinarith only [d,congrArg (fun x : ℝ => 2*Real.pi*x) d]
  rw [eq]
  exact Prod.ext (Real.cos_add_nat_mul_two_pi _ _) (Real.sin_add_nat_mul_two_pi _ _)

/-- At the first vertex of the regular star polygon the viewed boundary
subtends exactly the smaller angular sector between its two incident edges. -/
theorem star_increment (n j : ℕ) (hn : 3 ≤ n) (cp : j.Coprime n)
    (half : 2*(j%n) < n) :
    (∑ i : Fin n,increment (vertex n 0) (ray ((j:ℝ)*start n i.val)) (ray ((j:ℝ)*start n (i.val+1)))) =
      1-2*(((j%n:ℕ):ℝ))/n := by
  classical
  let o := vertex n 0
  let z := fun i : ℕ => ray ((j:ℝ)*start n i)
  let r := j%n
  let a : ℝ := Real.pi*(r:ℝ)/n
  let base := Real.pi/2
  have np : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have rpos : 0 < r := by
    by_contra! zero
    have dvd : n∣j := Nat.dvd_iff_mod_eq_zero.mpr (by change r=0; omega)
    exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < n) dvd (dvd_refl n) cp
  have rp : (0:ℝ) < r := by exact_mod_cast rpos
  have h2 : 2*(r:ℝ) < n := by exact_mod_cast half
  have apos : 0 < a := div_pos (mul_pos Real.pi_pos rp) nr
  have below : 2*a < Real.pi := by
    dsimp [a]; rw [mul_div_assoc',div_lt_iff₀ nr]
    nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr h2)]
  have z0 : z 0=o := by simp [z,o,vertex,start]
  have zn : z n=o := by rw [show z n=ray (2*Real.pi*((j*n)%n:ℕ)/n) from star_residue n j np n]; simp [o,vertex,start]
  have strict (i : ℕ) (ip : 0 < i) (ih : i < n) : 0 < det (ray base) (z i-o) := by
    let s := (j*i)%n
    have ns : 0 < s := by
      by_contra! zero
      have dvd : n∣j*i := Nat.dvd_iff_mod_eq_zero.mpr (by change s=0; omega)
      exact (not_le_of_gt ih) (Nat.le_of_dvd ip (cp.symm.dvd_of_dvd_mul_left dvd))
    have sn : (s:ℝ) < n := by exact_mod_cast Nat.mod_lt (j*i) np
    let θ : ℝ := Real.pi*(s:ℝ)/n
    have pos : 0 < θ := div_pos (mul_pos Real.pi_pos (by exact_mod_cast ns)) nr
    have up : θ < Real.pi := (div_lt_iff₀ nr).mpr (mul_lt_mul_of_pos_left sn Real.pi_pos)
    have sin := Real.sin_pos_of_pos_of_lt_pi pos up
    rw [show z i=ray (2*θ) by dsimp only [z]; rw [star_residue n j np]; dsimp [θ,s]; congr 1; ring]
    simp only [base,det,ray,o,vertex,start,Nat.cast_zero,zero_mul,Real.cos_zero,Real.sin_zero,
      Real.sin_pi_div_two,Real.cos_pi_div_two,Prod.fst_sub,Prod.snd_sub,one_mul,sub_zero]
    nlinarith only [Real.cos_two_mul θ,Real.sin_sq_add_cos_sq θ,sq_pos_of_pos sin]
  have first : z 1=ray (2*a) := by
    dsimp only [z]
    rw [star_residue n j np]
    simp only [Nat.mul_one]
    dsimp [a,r]; congr 1; ring
  have last : z (n-1)=ray (-2*a) := by
    have rem : (j*(n-1))%n=n-r := by
      have ne : j*(n-1)+j=j*n := by rw [← Nat.mul_succ,show (n-1).succ=n by omega]
      have er : j*(n-1) ≡ n-r [MOD n] := by
        apply Nat.ModEq.add_right_cancel (Nat.mod_modEq j n).symm
        rw [ne,show n-r+r=n by dsimp [r]; exact Nat.sub_add_cancel (Nat.mod_lt _ np).le]
        simp [Nat.ModEq]
      exact (show (j*(n-1))%n=(n-r)%n from er).trans (Nat.mod_eq_of_lt (by omega))
    have eq : 2*Real.pi*(((n-r:ℕ):ℝ))/n=(-2*a)+2*Real.pi := by
      dsimp [a]; rw [Nat.cast_sub (show r ≤ n by dsimp [r]; omega)]
      field_simp [nr.ne']; ring
    dsimp only [z]
    rw [star_residue n j np,rem,eq,ray_period]
  have xo : o=ray 0 := by simp [o,vertex,start]
  have nearFirst : z 1=o+(2*Real.sin a) • ray (base+a) := by
    have eq := LocalAngles.ray_mid_chord a a
    rw [first,xo]
    have z : ray (2*a)-ray 0=(2*Real.sin a) • ray (base+a) := by simpa [base,two_mul,add_comm] using eq
    rw [← z]; abel
  have nearLast : z (n-1)=o+(2*Real.sin a) • ray (base+Real.pi-a) := by
    have eq := LocalAngles.ray_mid_chord (-a) (-a)
    rw [last,xo]
    have neg : ray (base+Real.pi-a)= -ray (-a+base) := by
      rw [show base+Real.pi-a=(-a+base)+Real.pi by ring]
      apply Prod.ext <;> simp [ray]
    have z : ray (-2*a)-ray 0=(2*Real.sin a) • ray (base+Real.pi-a) := by
      rw [neg]; simpa [base,show -a+-a= -2*a by ring] using eq
    rw [← z]; abel
  let f := fun i : ℕ => if i=0 then bearing base o (z 1)/Real.pi else
    if i=n then bearing base o (z (n-1))/Real.pi else bearing base o (z i)/Real.pi
  have inc (i : ℕ) (hi : i < n) : increment o (z i) (z (i+1))=f (i+1)-f i := by
    by_cases zero : i=0
    · subst i
      rw [z0,vanishes _ _ _ (by simp [det])]
      simp [f,show 1≠n by omega]
    by_cases end' : i+1=n
    · rw [end',zn,vanishes _ _ _ (by simp [det])]
      simp [f,zero,hi.ne,show n≠0 by omega,show n-1=i by omega]
    simp only [f,if_neg zero,if_neg hi.ne,if_neg (by omega : i+1≠0),if_neg end']
    exact halfplane_increment base o _ _ (strict i (by omega) hi) (strict (i+1) (by omega) (by omega))
  have between := halfplane_increment base o (z 1) (z (n-1)) (strict 1 (by omega) (by omega))
    (strict (n-1) (by omega) (by omega))
  have pos := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi apos (by linarith : a < Real.pi))
  have viewed := increment_rays o (base+a) (base+Real.pi-a) _ _ pos pos ⟨by linarith,by linarith⟩
  rw [← nearFirst,← nearLast] at viewed
  change (∑ i : Fin n,increment o (z i.val) (z (i.val+1)))=_
  calc
    _ = ∑ i∈Finset.range n,(f (i+1)-f i) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => increment o (z i) (z (i+1)))]
      exact Finset.sum_congr rfl (fun i hi => inc i (Finset.mem_range.mp hi))
    _ = f n-f 0 := Finset.sum_range_sub f n
    _ = increment o (z 1) (z (n-1)) := by simpa [f,np.ne'] using between.symm
    _ = _ := by rw [viewed]; dsimp [a,r]; field_simp [Real.pi_ne_zero,nr.ne']; ring

/-- Radial edges of an oriented fan cancel, even if a transformed centre
lies on several of the fan lines. -/
theorem fan_telescope (n : ℕ) (o c : Point) (z : ℕ→Point) (close : z n=z 0) :
    (∑ i : Fin n,(increment o c (z i.val)+increment o (z i.val) (z (i.val+1))+
      increment o (z (i.val+1)) c))=
      ∑ i : Fin n,increment o (z i.val) (z (i.val+1)) := by
  let f (i : ℕ) := increment o c (z i)
  have dif (i : ℕ) :
      increment o c (z i)+increment o (z i) (z (i+1))+increment o (z (i+1)) c=
      increment o (z i) (z (i+1))-(f (i+1)-f i) := by
    rw [opposite o c (z (i+1))]; dsimp [f]; ring
  simp_rw [dif]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i),
    Finset.sum_range_sub,show f n=f 0 by simp [f,close],sub_self,sub_zero]

end RegularPolygonTiling.CornerWinding
