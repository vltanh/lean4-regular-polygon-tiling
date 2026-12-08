module

public import RegularPolygonTiling.RoutingWords

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Set Label

def fromEnd (t : Triangle) : Label → Point
  | A => t.q | B => t.r | C => t.p

def toEnd (t : Triangle) : Label → Point
  | A => t.r | B => t.p | C => t.q

private theorem edge_code {t : Triangle} {a b w : Point} (e : IsTileEdge t a b w) :
    ∃ l, (fromEnd t l=a ∧ toEnd t l=b) ∨ (fromEnd t l=b ∧ toEnd t l=a) := by
  rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals first | exact ⟨A,Or.inl ⟨rfl,rfl⟩⟩ | exact ⟨B,Or.inl ⟨rfl,rfl⟩⟩ | exact ⟨C,Or.inl ⟨rfl,rfl⟩⟩ |
    exact ⟨A,Or.inr ⟨rfl,rfl⟩⟩ | exact ⟨B,Or.inr ⟨rfl,rfl⟩⟩ | exact ⟨C,Or.inr ⟨rfl,rfl⟩⟩

def BankSide (t : Triangle) (l : Label) (f : Point →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  f (fromEnd t l)=c ∧ f (toEnd t l)=c ∧ ∀ z∈t.region,f z ≤ c

/-- Union of whole tile sides on the supporting line, viewed from one
open half-plane. A tile merely touching the line at a corner contributes
nothing. -/
def bank {m : ℕ} (p : Fin m → Triangle) (f : Point →ₗ[ℝ] ℝ) (c : ℝ) : Set Point :=
  ⋃ i, ⋃ l, ⋃ _ : BankSide (p i) l f c, segment ℝ (fromEnd (p i) l) (toEnd (p i) l)

theorem bank_closed {m : ℕ} (p : Fin m → Triangle) (f : Point →ₗ[ℝ] ℝ) (c : ℝ) :
    IsClosed (bank p f c) := by
  unfold bank
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro l
  apply isClosed_iUnion_of_finite
  intro _
  rw [segment_eq_image_lineMap]
  apply IsCompact.isClosed
  apply isCompact_Icc.image
  change Continuous (fun t : ℝ => AffineMap.lineMap (fromEnd (p i) l) (toEnd (p i) l) t)
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

theorem mem_bank {m : ℕ} {p : Fin m → Triangle} (i : Fin m) {a b w x : Point}
    (ed : IsTileEdge (p i) a b w) (on : x∈segment ℝ a b) (f : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (fa : f a=c) (fb : f b=c) (sup : ∀ z∈(p i).region,f z ≤ c) : x∈bank p f c := by
  obtain ⟨l,⟨ea,eb⟩|⟨ea,eb⟩⟩ := edge_code ed
  · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,mem_iUnion.mpr
      ⟨⟨by rwa [ea],by rwa [eb],sup⟩,by rwa [ea,eb]⟩⟩⟩
  · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,mem_iUnion.mpr
      ⟨⟨by rwa [ea],by rwa [eb],sup⟩,by rwa [ea,eb,segment_symm]⟩⟩⟩

/-- A closed set containing the relative interior of a segment except
possibly at finitely many points also contains the entire segment. -/
theorem close_segment (u v : Point) (uv : u≠v) (K V : Set Point) (cl : IsClosed K)
    (fin : V.Finite) (sub : ∀ x∈openSegment ℝ u v,x∉V → x∈K) : segment ℝ u v⊆K := by
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap u v
  have inj : Function.Injective L := AffineMap.lineMap_injective ℝ uv
  let T := L ⁻¹' K
  have tc : IsClosed T := cl.preimage (by dsimp [L]; fun_prop)
  have fp : (L ⁻¹' V).Finite := Set.Finite.preimage inj.injOn fin
  have mid : Ioo (0:ℝ) 1 ⊆ T := by
    intro x hx
    by_contra absent
    obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp tc.isOpen_compl x absent
    let d := min r (1-x)/2
    have dp : 0 < d := half_pos (lt_min rp (sub_pos.mpr hx.2))
    have dr : d < r := by dsimp [d]; linarith [min_le_left r (1-x)]
    have d1 : d < 1-x := by dsimp [d]; linarith [min_le_right r (1-x),hx.2]
    have small : Ioo x (x+d) ⊆ L ⁻¹' V := by
      intro y hy
      by_contra no
      have oo : L y∈openSegment ℝ u v := by
        rw [openSegment_eq_image_lineMap]
        exact ⟨y,⟨hx.1.trans hy.1,by linarith [hy.2]⟩,rfl⟩
      have kt : y∈T := sub (L y) oo no
      have inBall : y∈Metric.ball x r := by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2]
      exact (ball inBall) kt
    exact (Set.Ioo_infinite (by linarith : x < x+d)) (fp.subset small)
  have whole := closure_minimal mid tc
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at whole
  rw [segment_eq_image_lineMap]
  rintro x ⟨s,hs,rfl⟩
  exact whole hs

/-- For a line cutting through the polygon, the complete finite unions of
collinear tile sides on its two banks agree, including every T-junction
and every endpoint. -/
theorem bank_subset_opposite {n : ℕ} (d : RealDissection n) (f : Point →ₗ[ℝ] ℝ)
    (nf : f≠0) (c : ℝ) (across : ∃ w∈polygon n,c < f w) :
    bank d.pieces f c ⊆ bank d.pieces (-f) (-c) := by
  classical
  intro z hz
  obtain ⟨i,h⟩ := mem_iUnion.mp hz
  obtain ⟨l,h⟩ := mem_iUnion.mp h
  obtain ⟨hbank,hz⟩ := mem_iUnion.mp h
  let t := d.pieces i
  let u := fromEnd t l
  let v := toEnd t l
  have hu : u∈t.vertices := by cases l <;> simp [u,fromEnd,Triangle.vertices]
  have hv : v∈t.vertices := by cases l <;> simp [v,toEnd,Triangle.vertices]
  have nd : t.nondegenerate := by
    apply sub_ne_zero.mp
    change t.cross≠0
    intro zero
    have h := abs_cross_of_congruent (d.congruent i)
    change |t.cross|=|d.prototype.cross| at h
    rw [zero,abs_zero] at h
    exact (sub_ne_zero.mpr d.nd) (abs_eq_zero.mp h.symm)
  have uv : u≠v := by
    have hr : t.cross≠0 := sub_ne_zero.mpr nd
    cases l <;> dsimp only [u,v,fromEnd,toEnd] <;> intro same <;>
      unfold Triangle.cross at hr <;> rw [same] at hr <;> apply hr <;> ring
  let V := ⋃ k : Fin d.count, (d.pieces k).vertices
  have fin : V.Finite := Set.finite_iUnion (fun k => by simp [Triangle.vertices])
  apply close_segment u v uv (bank d.pieces (-f) (-c)) V (bank_closed _ _ _) fin _ hz
  intro x inside no
  have none (k : Fin d.count) : x∉(d.pieces k).vertices := fun present => no (mem_iUnion.mpr ⟨k,present⟩)
  obtain ⟨j,_,lower,a,b,w,e,on,fa,fb⟩ := opposing_tile d i f nf c hbank.2.2 u v x uv
    (subset_convexHull ℝ t.vertices hu) (subset_convexHull ℝ t.vertices hv) hbank.1 hbank.2.1 inside across none
  exact mem_bank j e (openSegment_subset_segment ℝ a b on) (-f) (-c) (congrArg Neg.neg fa)
    (congrArg Neg.neg fb) (fun y hy => neg_le_neg (lower y hy))

theorem banks_equal {n : ℕ} (d : RealDissection n) (f : Point →ₗ[ℝ] ℝ)
    (nf : f≠0) (c : ℝ) (above : ∃ w∈polygon n,c < f w) (below : ∃ w∈polygon n,f w < c) :
    bank d.pieces f c = bank d.pieces (-f) (-c) := by
  apply Set.Subset.antisymm (bank_subset_opposite d f nf c above)
  obtain ⟨w,hw,low⟩ := below
  simpa using bank_subset_opposite d (-f) (neg_ne_zero.mpr nf) (-c) ⟨w,hw,neg_lt_neg low⟩

end RegularPolygonTiling.MismatchRouting
