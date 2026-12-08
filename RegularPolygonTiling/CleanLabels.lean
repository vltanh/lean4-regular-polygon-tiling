module

public import RegularPolygonTiling.MarkedRays

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Label Fan RadialFans Set

/-- Coordinates and angles of a labelled vertex. In the swapped convention
the marked side is opposite the original second vertex. -/
def labelPoint (t : Triangle) (swap : Bool) (l : Label) : Point :=
  match tagOf swap l with | A => t.p | B => t.q | C => t.r

def labelAngle (t : Triangle) (swap : Bool) (l : Label) : ℝ :=
  match tagOf swap l with | A => t.A | B => t.B | C => t.C

theorem labelPoint_mem (t : Triangle) (swap : Bool) (l : Label) :
    labelPoint t swap l∈t.vertices := by
  cases swap <;> cases l <;> simp [Triangle.vertices,labelPoint,tagOf]

theorem labelPoint_injective (t : Triangle) (nd : t.nondegenerate) (swap : Bool) :
    Function.Injective (labelPoint t swap) := by
  have pq : t.p≠t.q := by
    intro eq
    apply nd
    rw [eq]
    ring
  have qr : t.q≠t.r := by
    intro eq
    apply nd
    rw [eq]
    ring
  have rp : t.r≠t.p := by
    intro eq
    apply nd
    rw [eq]
    ring
  intro i j h
  cases swap <;> cases i <;> cases j <;> simp_all [labelPoint,tagOf]

/-- Read the labels at the three vertices in the geometrically prescribed order. -/
structure Reads (t : Triangle) (swap : Bool) (s : Supported) (x y z : Point) : Prop where
  left : labelPoint t swap s.left=x
  right : labelPoint t swap s.right=y
  apex : labelPoint t swap s.apex=z

theorem Reads.edge {t : Triangle} {b : Bool} {s : Supported} {x y z : Point}
    (h : Reads t b s x y z) : IsTileEdge t x y z := by
  rw [← h.left,← h.right,← h.apex]
  cases b <;> cases s
  all_goals dsimp [IsTileEdge,labelPoint,tagOf,Supported.left,Supported.right,Supported.apex]
  all_goals first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _ |
    exact List.Perm.cons _ (List.Perm.swap _ _ _) |
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _) |
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)) |
    exact (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

theorem read_exists (t : Triangle) (swap : Bool) {x y z : Point} (e : IsTileEdge t x y z) :
    ∃ s, Reads t swap s x y z := by
  rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals cases swap
  all_goals first | exact ⟨.ABC,rfl,rfl,rfl⟩ | exact ⟨.ACB,rfl,rfl,rfl⟩ |
    exact ⟨.BAC,rfl,rfl,rfl⟩ | exact ⟨.BCA,rfl,rfl,rfl⟩ |
    exact ⟨.CAB,rfl,rfl,rfl⟩ | exact ⟨.CBA,rfl,rfl,rfl⟩

theorem label_side (t : Triangle) (swap : Bool) (l r : Label) (ne : l≠r) :
    ∃ e, Leaves t e (labelPoint t swap l) (labelPoint t swap r) ∧
      (tagOf swap e=A ↔ marked l r=true) := by
  cases swap <;> cases l <;> cases r <;> try contradiction
  all_goals first | exact ⟨A,Or.inl ⟨rfl,rfl⟩,by decide⟩ | exact ⟨A,Or.inr ⟨rfl,rfl⟩,by decide⟩ |
    exact ⟨B,Or.inl ⟨rfl,rfl⟩,by decide⟩ | exact ⟨B,Or.inr ⟨rfl,rfl⟩,by decide⟩ |
    exact ⟨C,Or.inl ⟨rfl,rfl⟩,by decide⟩ | exact ⟨C,Or.inr ⟨rfl,rfl⟩,by decide⟩

theorem matched {n : ℕ} (d : RealDissection n) (swap : Bool) (x : Point)
    (clean : ¬SharedMismatch d swap x) (i j : Fin d.count) (a b c e : Label)
    (ab : a≠b) (ce : c≠e) (atI : labelPoint (d.pieces i) swap a=x)
    (atJ : labelPoint (d.pieces j) swap c=x) (θ l h : ℝ) (lp : 0 < l) (hp : 0 < h)
    (il : labelPoint (d.pieces i) swap b=x+l • ray θ)
    (jl : labelPoint (d.pieces j) swap e=x+h • ray θ) : marked a b=marked c e := by
  obtain ⟨u,iu,tagU⟩ := label_side (d.pieces i) swap a b ab
  obtain ⟨v,jv,tagV⟩ := label_side (d.pieces j) swap c e ce
  rw [atI,il] at iu
  rw [atJ,jl] at jv
  have rayEq (u v : ℝ) (up : 0 < u) :
      (x+v • ray θ)-x=(v/u) • ((x+u • ray θ)-x) := by
    simp only [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ up.ne']
  cases U : marked a b <;> cases V : marked c e <;> try rfl
  · exact (clean ⟨j,i,v,u,_,_,l/h,tagV.mpr V,fun h => by simpa [U] using tagU.mp h,
      jv,iu,div_pos lp hp,rayEq h l hp⟩).elim
  · exact (clean ⟨i,j,u,v,_,_,h/l,tagU.mpr U,fun h => by simpa [V] using tagV.mp h,
      iu,jv,div_pos hp lp,rayEq l h lp⟩).elim

/-- Angle at two parametrized boundary rays. -/
theorem angle_of_rays (x : Point) (l h a b : ℝ) (ap : 0 < a) (bp : 0 < b)
    (width : h-l∈Icc (0:ℝ) Real.pi) :
    angleAt x (x+a • ray l) (x+b • ray h)=(h-l)/Real.pi := by
  have sq (u t : ℝ) : squaredDistance x (x+u • ray t)=u^2 := by
    dsimp [squaredDistance,ray]
    linear_combination u^2*(Real.sin_sq_add_cos_sq t)
  have dotEq : ((x+a • ray l).1-x.1)*((x+b • ray h).1-x.1)+
      ((x+a • ray l).2-x.2)*((x+b • ray h).2-x.2)=a*b*Real.cos (h-l) := by
    rw [Real.cos_sub]; dsimp [ray]; ring
  have ratio : a*b*Real.cos (h-l)/(a*b)=Real.cos (h-l) := (div_eq_iff (mul_pos ap bp).ne').mpr (by ring)
  rw [angleAt,sq,sq,Real.sqrt_sq ap.le,Real.sqrt_sq bp.le,dotEq,ratio,Real.arccos_cos width.1 width.2]

theorem point_angle (s t : Triangle) (con : s.congruent t) (swap : Bool)
    (l : Label) {x y z : Point} (e : IsTileEdge s x y z) (atX : labelPoint s swap l=x)
    (nd : s.nondegenerate) : angleAt x y z=labelAngle t swap l := by
  have eq : angleAt s.p s.q s.r=t.A ∧ angleAt s.q s.r s.p=t.B ∧ angleAt s.r s.p s.q=t.C := by
    simpa [Triangle.angles,Triangle.A,Triangle.B,Triangle.C] using angles_sss con
  have inj := labelPoint_injective s nd false
  have pq : s.p≠s.q := fun h => (by decide : A≠B) (inj (show labelPoint s false A=labelPoint s false B from h))
  have qr : s.q≠s.r := fun h => (by decide : B≠C) (inj (show labelPoint s false B=labelPoint s false C from h))
  have rp : s.r≠s.p := fun h => (by decide : C≠A) (inj (show labelPoint s false C=labelPoint s false A from h))
  rcases perm3 e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals cases swap <;> cases l <;> simp only [tagOf,labelPoint,labelAngle,Triangle.A,Triangle.B,Triangle.C] at atX ⊢
  all_goals first | exact eq.1 | exact eq.2.1 | exact eq.2.2 |
    exact (angle_reverse _ _ _).trans eq.1 | exact (angle_reverse _ _ _).trans eq.2.1 |
    exact (angle_reverse _ _ _).trans eq.2.2 | exact (pq atX).elim | exact (pq atX.symm).elim |
    exact (qr atX).elim | exact (qr atX.symm).elim | exact (rp atX).elim | exact (rp atX.symm).elim

theorem label_sum (t : Triangle) (nd : t.nondegenerate) (s : Bool) (a b c : Label)
    (ab : a≠b) (bc : b≠c) (ac : a≠c) :
    labelAngle t s a+labelAngle t s b+labelAngle t s c=1 := by
  have sum := triangle_angle_sum t nd
  cases s <;> cases a <;> cases b <;> cases c <;> try contradiction
  all_goals dsimp [labelAngle,tagOf]; linarith only [sum]

def atLabel {m : ℕ} (p : Fin m → Triangle) (s : Bool) (x : Point) (l : Label) :
    Finset (Fin m) := by classical exact Finset.univ.filter (fun i => labelPoint (p i) s l=x)

theorem one_at {m : ℕ} (p : Fin m → Triangle) (s : Bool) (x : Point)
    (counts : (vertexCounts p x).p=1 ∧ (vertexCounts p x).q=1 ∧ (vertexCounts p x).r=1)
    (l : Label) : ∃! i,labelPoint (p i) s l=x := by
  classical
  have n : (atLabel p s x l).card=1 := by
    cases s <;> cases l <;> first | exact counts.1 | exact counts.2.1 | exact counts.2.2
  obtain ⟨i,eq⟩ := Finset.card_eq_one.mp n
  have mem (j : Fin m) : labelPoint (p j) s l=x ↔ j=i := by
    change _ ↔ _
    have h : j∈atLabel p s x l ↔ j=i := by rw [eq,Finset.mem_singleton]
    simpa [atLabel] using h
  exact ⟨i,(mem i).mpr rfl,fun j => (mem j).mp⟩

end RegularPolygonTiling.MismatchRouting
