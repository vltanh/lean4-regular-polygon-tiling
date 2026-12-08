module

public import RegularPolygonTiling.RegularSideRatio

@[expose] public section
noncomputable section
namespace RegularPolygonTiling

namespace RegularDefects

/-- The coefficient of the larger angle at a noncorner cannot exceed the
number of half-turns there. Order five uses the parity of the equation. -/
private theorem noncorner_bound (n f g b : ℕ) (hn : AllowedOrder n) (hb : b ≤ 2)
    (eq : ((n:ℤ)-2)*f+2*g=(n:ℤ)*b) : f ≤ b := by
  have ng : 5 ≤ n := by obtain ⟨_,_,_,_⟩ := hn; omega
  by_cases five : n=5
  · subst n; omega
  have nz : (7:ℤ) ≤ n := by exact_mod_cast (show 7 ≤ n by have := hn.2.2.2; omega)
  by_contra! h
  have lb : (b:ℤ)+1 ≤ f := by exact_mod_cast (show b+1 ≤ f by omega)
  have step := mul_le_mul_of_nonneg_left lb (by linarith : 0 ≤ (n:ℤ)-2)
  have hb' : (b:ℤ) ≤ 2 := by exact_mod_cast hb
  nlinarith [Int.natCast_nonneg g]

/-- Count angular defects with multiplicity. A corner normally contributes
one larger angle and zero smaller angles. Other normal vertices have equal
counts. The total of the defects, including exceptional corners, is two. -/
private theorem budget {ι : Type*} (V K : Finset ι) (inside : K⊆V)
    (n : ℕ) (hn : AllowedOrder n) (nk : K.card=n) (f g : ι → ℕ)
    (balance : ∑ x∈V, f x=∑ x∈V, g x)
    (corners : ∀ x∈K, ((n:ℤ)-2)*f x+2*g x=(n:ℤ)-2)
    (others : ∀ x∈V, x∉K → ∃ b : ℕ, b ≤ 2 ∧ ((n:ℤ)-2)*f x+2*g x=(n:ℤ)*b) :
    ∃ D : Finset ι, D⊆V ∧ D.card ≤ 2 ∧
      (∀ x∈K, x∉D → f x=1 ∧ g x=0) ∧ (∀ x∈V, x∉K → x∉D → f x=g x) := by
  classical
  have ng : (5:ℤ) ≤ n := by
    exact_mod_cast (show 5 ≤ n by obtain ⟨_,_,_,_⟩ := hn; omega)
  let b (x : ι) : ℕ := if x∈K then 1 else if h : x∈V ∧ x∉K then
    Classical.choose (others x h.1 h.2) else 0
  let d (x : ι) := b x-f x
  let k (x : ι) : ℤ := if x∈K then 1 else 0
  have localEq (x : ι) (hx : x∈V) :
      2*((g x:ℤ)-f x)=(n:ℤ)*(d x)-2*k x := by
    by_cases hk : x∈K
    · have eq := corners x hk
      have fle : f x ≤ 1 := by
        by_contra! violation
        have two : (2:ℤ) ≤ f x := by exact_mod_cast (show 2 ≤ f x by omega)
        nlinarith [mul_le_mul_of_nonneg_left two (by linarith : 0 ≤ (n:ℤ)-2),Int.natCast_nonneg (g x)]
      have bd : b x=1 := by simp [b,hk]
      have df : (d x:ℤ)=1-(f x:ℤ) := by dsimp only [d]; rw [bd,Nat.cast_sub fle]; norm_num
      rw [df]; simp only [k,if_pos hk]; linarith only [eq]
    · have hv : x∈V ∧ x∉K := ⟨hx,hk⟩
      obtain ⟨bc,ec⟩ := Classical.choose_spec (others x hx hk)
      have bw : b x=Classical.choose (others x hx hk) := by simp [b,hk,hv]
      rw [← bw] at bc ec
      have fl := noncorner_bound n (f x) (g x) (b x) hn bc ec
      have df : (d x:ℤ)=(b x:ℤ)-(f x:ℤ) := Nat.cast_sub fl
      rw [df]; simp only [k,if_neg hk,mul_zero,sub_zero]; linarith only [ec]
  have sk : ∑ x∈V, k x=(n:ℤ) := by
    have sub : V.filter (fun x => x∈K) = K := by
      ext x; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨inside h,h⟩⟩
    simp only [k,← Finset.sum_filter,sub,Finset.sum_const,one_mul,nsmul_eq_mul,mul_one,nk]
  have bz : (∑ x∈V, (f x:ℤ))=∑ x∈V,(g x:ℤ) := by exact_mod_cast balance
  have z := Finset.sum_congr (s₁:=V) (s₂:=V) rfl localEq
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,sk,← bz,sub_self,mul_zero] at z
  have tot : ∑ x∈V, d x=2 := by
    have h : (n:ℤ)*((∑ x∈V,(d x:ℤ))-2)=0 := by linear_combination -z
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by linarith)))
  let D := V.filter (fun x => d x≠0)
  have ds : D⊆V := Finset.filter_subset _ _
  have card : D.card ≤ 2 := by
    have each : ∀ x∈D, 1 ≤ d x := by intro x hx; have := (Finset.mem_filter.mp hx).2; omega
    calc
      _ = ∑ _x∈D, 1 := by simp
      _ ≤ ∑ x∈D, d x := Finset.sum_le_sum each
      _ ≤ ∑ x∈V, d x := Finset.sum_le_sum_of_subset_of_nonneg ds (by intros; omega)
      _ = _ := tot
  have dz (x : ι) (hx : x∈V) (nd : x∉D) : d x=0 := by
    by_contra h; exact nd (Finset.mem_filter.mpr ⟨hx,h⟩)
  refine ⟨D,ds,card,?_,?_⟩
  · intro x hx nd
    have eq := localEq x (inside hx)
    rw [dz x (inside hx) nd] at eq
    simp [k,hx] at eq
    have ce := corners x hx
    have rel : (f x:ℤ)=(g x:ℤ)+1 := by omega
    rw [rel] at ce
    have gg : (n:ℤ)*(g x)=0 := by linear_combination ce
    have zero : g x=0 := by exact_mod_cast (mul_eq_zero.mp gg).resolve_left (by linarith)
    exact ⟨by omega,zero⟩
  · intro x hx nk nd
    have eq := localEq x hx
    rw [dz x hx nd] at eq
    simp [k,nk] at eq
    omega

end RegularDefects

/-- For a regular tiling there are at most two exceptional vertices, counting
both abnormal polygon corners and noncorners with unequal multiplicities. -/
theorem regular_exceptional_vertices {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (paired : ∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) :
    ∃ D : Finset Point, D⊆tilingVertices n d.pieces ∧ D.card ≤ 2 ∧
      (∀ x∈polygonCorners n, x∉D →
        (d.prototype.C=2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).r=0) ∨
        (d.prototype.C=1-2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=0 ∧ (vertexCounts d.pieces x).r=1)) ∧
      (∀ x∈tilingVertices n d.pieces, x∉polygonCorners n → x∉D →
        (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).r) := by
  classical
  let K := polygonCorners n
  let V := tilingVertices n d.pieces
  let p (x : Point) := (vertexCounts d.pieces x).p
  let r (x : Point) := (vertexCounts d.pieces x).r
  have sub : K⊆V := Finset.subset_union_left
  have np : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by have := hn.1; omega)
  obtain ⟨sp,_,sr⟩ := total_vertex_counts n d.pieces
  have bal : ∑ x∈V, p x=∑ x∈V,r x := sp.trans sr.symm
  obtain ⟨corners,other⟩ := real_vertex_sums d hn.1
  have obtainBudget (f g : Point → ℕ) (sum : ∑ x∈V, f x=∑ x∈V,g x)
      (we : ∀ x∈V, (n:ℝ)*(vertexCounts d.pieces x).realWeight d.prototype=
        ((n:ℝ)-2)*f x+2*g x) :=
    RegularDefects.budget V K sub n hn (card_polygonCorners n hn.1) f g sum
      (fun x hx => by
        have e := we x (sub hx)
        rw [corners x hx] at e
        have eq : ((n:ℝ)-2)*f x+2*g x=(n:ℝ)-2 := by rw [← e]; field_simp [np] <;> ring
        exact_mod_cast eq)
      (fun x hx nk => by
        obtain ⟨b,bb,eq⟩ := other x hx nk
        refine ⟨b,bb,?_⟩
        have e := we x hx
        rw [eq] at e
        exact_mod_cast e.symm)
  have tot := triangle_angle_sum d.prototype d.nd
  have wt (x : Point) (hx : x∈V) : (vertexCounts d.pieces x).realWeight d.prototype =
      (p x:ℝ)*(1-d.prototype.C)+(r x:ℝ)*d.prototype.C := by
    unfold Counts.realWeight
    rw [← paired x hx]
    change (p x:ℝ)*_+(p x:ℝ)*_+(r x:ℝ)*_ = _
    linear_combination (p x:ℝ)*tot
  rcases unpaired_vertex_angle d hn paired with e|e
  · obtain ⟨D,ss,cap,corner,rest⟩ := obtainBudget p r bal (fun x hx => by
      rw [wt x hx,e]; field_simp [np] <;> ring)
    exact ⟨D,ss,cap,fun x hx hD => Or.inl ⟨e,corner x hx hD⟩,rest⟩
  · obtain ⟨D,ss,cap,corner,rest⟩ := obtainBudget r p bal.symm (fun x hx => by
      rw [wt x hx,e]; field_simp [np] <;> ring)
    exact ⟨D,ss,cap,fun x hx hD => Or.inr ⟨e,(corner x hx hD).2,(corner x hx hD).1⟩,
      fun x hx hK hD => (rest x hx hK hD).symm⟩

end RegularPolygonTiling
