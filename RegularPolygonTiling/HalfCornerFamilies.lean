module

public import RegularPolygonTiling.FrozenAngles

@[expose] public section

namespace RegularPolygonTiling.HalfCorner

def FiveSmall (n : ℕ) (b : ℚ) : Prop :=
  (3:ℚ)*n*b=2 ∨ (n:ℚ)*b=1 ∨ (3:ℚ)*n*b=4 ∨ (n:ℚ)*b=2 ∨ (n:ℚ)*b=4

private def top (j : Fin 3) : ℤ := if j.val=2 then 2 else 1
private def shift (j : Fin 3) : ℤ := if j.val=0 then -2 else 0

/-- This finite computation uses only integer coefficients of linear
polynomials. Its input is independent of the polygon order. -/
private theorem choices : ∀ (p : Fin 5) (q r : Fin 8) (j : Fin 3), q.val < r.val →
    let P : ℤ := p.val
    let Q : ℤ := q.val
    let R : ℤ := r.val
    let H := 2*(R-Q)
    let A := R-Q
    let B := P+R-2*top j
    let C := 2*top j-P-Q
    let V := 2*(R-P-shift j)
    let W := 2*(shift j+P-Q)
    (2 ≤ H ∧ H ≤ 14) ∧ (-32 ≤ V ∧ V ≤ 32) ∧ (-32 ≤ W ∧ W ≤ 32) ∧
    (B < 0 ∨ C < B ∨ (C=B ∧ W < V) ∨
      (B=0 ∧ (V ≤ 0 ∨ 3*V=2*H ∨ V=H ∨ 3*V=4*H ∨ V=2*H ∨ V=4*H)) ∨
      ((H ≤ 10*A ∧ H ≤ 10*B ∧ H ≤ 10*C) ∧ (-14 ≤ V ∧ V ≤ 14) ∧ (-14 ≤ W ∧ W ≤ 14))) := by
  decide +kernel

/-- Every positive-angle large-order half-corner that survives integral
vertex balance has one of five specified values for its smaller companion. -/
theorem five_small {ι : Type*} (n : ℕ) (hn : 421 ≤ n) (M : Finset ι) (v : ι → Counts)
    (a b c : ℚ) (half : a=cornerAngle n/2) (bp : 0 < b) (bc : b ≤ c) (sum : a+b+c=1)
    (balanceP : (∑ i∈M, ((v i).p:ℤ))=∑ i∈M,((v i).r:ℤ))
    (balanceQ : (∑ i∈M, ((v i).q:ℤ))=∑ i∈M,((v i).r:ℤ))
    (weight : ∀ i∈M, (v i).p*a+(v i).q*b+(v i).r*c∈[cornerAngle n,1,2])
    (corner : ∃ i∈M, (v i).p*a+(v i).q*b+(v i).r*c=cornerAngle n)
    (unpaired : ∃ i∈M, (v i).q < (v i).r) : FiveSmall n b := by
  obtain ⟨i,hi,qr⟩ := unpaired
  let p := (v i).p
  let q := (v i).q
  let r := (v i).r
  let T : ℚ := p*a+q*b+r*c
  have target : T∈[cornerAngle n,1,2] := weight i hi
  obtain ⟨pc,rc⟩ := row_bounds n p q r a b c T (by omega) half bp bc sum rfl target qr
  have nr : (421:ℚ) ≤ n := by exact_mod_cast hn
  have np : (0:ℚ) < n := by linarith
  have ea : 2*(n:ℚ)*a=n-2 := by rw [half,cornerAngle]; field_simp [np.ne'] <;> ring
  have data : ∃ j : Fin 3, T*n=(top j:ℚ)*n+(shift j:ℚ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at target
    rcases target with z|z|z
    · refine ⟨0,?_⟩; rw [z,cornerAngle]; norm_num [top,shift]; field_simp [np.ne']; ring
    · exact ⟨1,by rw [z]; norm_num [top,shift]⟩
    · exact ⟨2,by rw [z]; norm_num [top,shift]⟩
  obtain ⟨j,eq⟩ := data
  let H : ℤ := 2*((r:ℤ)-q)
  let A : ℤ := (r:ℤ)-q
  let B : ℤ := (p:ℤ)+r-2*top j
  let C : ℤ := 2*top j-p-q
  let V : ℤ := 2*((r:ℤ)-p-shift j)
  let W : ℤ := 2*(shift j+p-q)
  have tag := choices ⟨p,pc⟩ ⟨q,by omega⟩ ⟨r,rc⟩ j qr
  change (2 ≤ H ∧ H ≤ 14) ∧ (-32 ≤ V ∧ V ≤ 32) ∧ (-32 ≤ W ∧ W ≤ 32) ∧
    (B < 0 ∨ C < B ∨ (C=B ∧ W < V) ∨
      (B=0 ∧ (V ≤ 0 ∨ 3*V=2*H ∨ V=H ∨ 3*V=4*H ∨ V=2*H ∨ V=4*H)) ∨
      ((H ≤ 10*A ∧ H ≤ 10*B ∧ H ≤ 10*C) ∧ (-14 ≤ V ∧ V ≤ 14) ∧ (-14 ≤ W ∧ W ≤ 14))) at tag
  obtain ⟨bound,vlim,wlim,tag⟩ := tag
  have ha : (H:ℚ)*n*a=(A:ℚ)*n+(-H:ℤ) := by
    dsimp [H,A]; push_cast; linear_combination ((r:ℚ)-q)*ea
  have hc : (H:ℚ)*n*c=(C:ℚ)*n+W := by
    dsimp [T] at eq
    dsimp [H,C,W]; push_cast
    linear_combination 2*eq-2*(q:ℚ)*(n:ℚ)*sum-((p:ℚ)-q)*ea
  have hb : (H:ℚ)*n*b=(B:ℚ)*n+V := by
    dsimp [H,A,B,C,V,W] at hc ha ⊢; push_cast at hc ha ⊢
    linear_combination 2*((r:ℚ)-q)*(n:ℚ)*sum-ha-hc
  have hpos : (0:ℚ) < H := by exact_mod_cast (show (0:ℤ) < H by omega)
  have hnb : (0:ℚ) < H*(n:ℚ)*b := mul_pos (mul_pos hpos np) bp
  have ordered := mul_le_mul_of_nonneg_left bc (mul_pos hpos np).le
  have bad₁ (z : B < 0) : False := by
    have le : (B:ℚ)≤-1 := by exact_mod_cast (show B≤-1 by omega)
    have m := mul_le_mul_of_nonneg_right le np.le
    have vl : (V:ℚ) ≤ 32 := by exact_mod_cast vlim.2
    linarith only [m,nr,vl,hb,hnb]
  have bad₂ (z : C < B) : False := by
    have sep : (1:ℚ) ≤ (B:ℚ)-C := by exact_mod_cast (show 1 ≤ B-C by omega)
    have m := mul_le_mul_of_nonneg_right sep np.le
    have vl : (-32:ℚ) ≤ V := by exact_mod_cast vlim.1
    have wl : (W:ℚ) ≤ 32 := by exact_mod_cast wlim.2
    nlinarith only [m,nr,vl,wl,hb,hc,ordered]
  rcases tag with neg|smaller|same|small|good
  · exact (bad₁ neg).elim
  · exact (bad₂ smaller).elim
  · obtain ⟨e,z⟩ := same
    have lt : (W:ℚ) < V := by exact_mod_cast z
    rw [e] at hc
    linarith only [hc,hb,lt,ordered]
  · obtain ⟨zero,vs⟩ := small
    rw [zero,Int.cast_zero,zero_mul,zero_add] at hb
    rcases vs with neg|x|x|x|x|x
    · have : (V:ℚ) ≤ 0 := by exact_mod_cast neg
      linarith only [this,hnb,hb]
    all_goals
      have e := congrArg (fun z : ℤ => (z:ℚ)) x
      push_cast at e
      unfold FiveSmall
      first | left; apply mul_left_cancel₀ hpos.ne'; linear_combination 3*hb+e
            | right; left; apply mul_left_cancel₀ hpos.ne'; linear_combination hb+e
            | right; right; left; apply mul_left_cancel₀ hpos.ne'; linear_combination 3*hb+e
            | right; right; right; left; apply mul_left_cancel₀ hpos.ne'; linear_combination hb+e
            | right; right; right; right; apply mul_left_cancel₀ hpos.ne'; linear_combination hb+e
  · exact (frozen_impossible hn M v a b c balanceP balanceQ weight corner H A B C (-H) V W bound
      good.1 ⟨⟨by omega,by omega⟩,good.2⟩ (by dsimp [H,V,W]; ring) ha hb hc).elim

end RegularPolygonTiling.HalfCorner
