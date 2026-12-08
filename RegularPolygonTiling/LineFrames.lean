module

public import RegularPolygonTiling.OrientedRoutes

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Fan Set Label CutIntervals

theorem actual_vertex {n : ℕ} (d : RealDissection n) {x : Point} {k : Fin d.count}
    (hx : x∈(d.pieces k).vertices) : x∈tilingVertices n d.pieces := by
  classical
  simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with h|h|h <;> simp only [tilingVertices,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] <;>
    first | exact Or.inr (Or.inl (Or.inl ⟨k,h.symm⟩))
          | exact Or.inr (Or.inl (Or.inr ⟨k,h.symm⟩))
          | exact Or.inr (Or.inr ⟨k,h.symm⟩)

theorem ends_members (t : Triangle) (l : Label) : fromEnd t l∈t.vertices ∧ toEnd t l∈t.vertices := by
  cases l <;> simp [fromEnd,toEnd,Triangle.vertices]

theorem CutChart.scale {f : Point →ₗ[ℝ] ℝ} {c : ℝ} (F : CutChart f c) {x y z : Point}
    (fx : f x=c) (fy : f y=c) (fz : f z=c) (diff : F.axis y-F.axis x≠0) :
    z-x=((F.axis z-F.axis x)/(F.axis y-F.axis x)) • (y-x) := by
  let r := (F.axis z-F.axis x)/(F.axis y-F.axis x)
  have fx' : f (x+r • (y-x))=c := by rw [map_add,map_smul,map_sub,fx,fy,sub_self,smul_zero,add_zero]
  have ax : F.axis (x+r • (y-x))=F.axis z := by
    rw [map_add,map_smul,map_sub,smul_eq_mul,show r*(F.axis y-F.axis x)=_ from div_mul_cancel₀ _ diff]
    ring
  have eq := F.inj_on_line fx' fz ax
  change z-x=r • (y-x); rw [← eq]; abel

namespace EdgeIndex
variable {n : ℕ} {d : RealDissection n} {f : Point →ₗ[ℝ] ℝ} {c : ℝ}

theorem from_boundary (F : CutChart f c) (nf : f≠0) (i : EdgeIndex d f c) {x : Point} (fx : f x=c) :
    ((intervals F nf).lo i=F.axis x → ∃ y, Leaves (d.pieces i.val.1) i.val.2 x y ∧ f y=c ∧ F.axis x < F.axis y) ∧
    ((intervals F nf).hi i=F.axis x → ∃ y, Leaves (d.pieces i.val.1) i.val.2 x y ∧ f y=c ∧ F.axis y < F.axis x) := by
  have le := (intervals F nf).positive i
  change min (F.axis i.left) (F.axis i.right) < max (F.axis i.left) (F.axis i.right) at le
  change (min (F.axis i.left) (F.axis i.right)=F.axis x → _) ∧ (max (F.axis i.left) (F.axis i.right)=F.axis x → _)
  rcases le_total (F.axis i.left) (F.axis i.right) with h|h
  · rw [min_eq_left h,max_eq_right h] at le ⊢
    constructor
    · intro v; have eq := F.inj_on_line i.property.1 fx v
      exact ⟨i.right,Or.inl ⟨eq,rfl⟩,i.property.2.1,v ▸ le⟩
    · intro v; have eq := F.inj_on_line i.property.2.1 fx v
      exact ⟨i.left,Or.inr ⟨rfl,eq⟩,i.property.1,v ▸ le⟩
  · rw [min_eq_right h,max_eq_left h] at le ⊢
    constructor
    · intro v; have eq := F.inj_on_line i.property.2.1 fx v
      exact ⟨i.left,Or.inr ⟨rfl,eq⟩,i.property.1,v ▸ le⟩
    · intro v; have eq := F.inj_on_line i.property.1 fx v
      exact ⟨i.right,Or.inl ⟨eq,rfl⟩,i.property.2.1,v ▸ le⟩

end EdgeIndex

structure LineFrame {n : ℕ} (d : RealDissection n) (L : Set Point) where
  f : Point →ₗ[ℝ] ℝ
  nf : f≠0
  c : ℝ
  frame : CutChart f c
  line_eq : L={x | f x=c}
  above : ∃ w∈polygon n,c < f w
  below : ∃ w∈polygon n,f w < c

abbrev CutLine {n : ℕ} (d : RealDissection n) := {L : Set Point // Nonempty (LineFrame d L)}

def CutLine.chart {n : ℕ} {d : RealDissection n} (L : CutLine d) := Classical.choice L.property

namespace LineFrame
variable {n : ℕ} {d : RealDissection n} {line : Set Point} (F : LineFrame d line)

abbrev I := EdgeIndex.intervals (d:=d) F.frame F.nf
abbrev J := EdgeIndex.intervals (d:=d) F.frame.opposite (neg_ne_zero.mpr F.nf)
abbrev ltag (sw : Bool) (i : EdgeIndex d F.f F.c) := tagOf sw i.val.2
abbrev rtag (sw : Bool) (i : EdgeIndex d (-F.f) (-F.c)) := tagOf sw i.val.2

def Starts (sw : Bool) (x : Point) : Prop :=
  x∈line ∧ (BankStart F.I F.J (F.ltag sw) (F.rtag sw) (F.frame.axis x) ∨
    BankStart F.J F.I (F.rtag sw) (F.ltag sw) (F.frame.axis x))

def Route (sw : Bool) (x y : Point) : Prop :=
  F.Starts sw x ∧ y∈line ∧ (BankRun F.I F.J (F.ltag sw) (F.frame.axis x) (F.frame.axis y) ∨
    BankRun F.J F.I (F.rtag sw) (F.frame.axis x) (F.frame.axis y))

theorem unique_source {sw : Bool} {x y z : Point} (h : F.Route sw x z) (k : F.Route sw y z) : x=y := by
  have endpoints {q : Point} (s : F.Starts sw q) :
      F.I.IsEndpoint (F.frame.axis q) ∧ F.J.IsEndpoint (F.frame.axis q) :=
    s.2.elim BankStart.endpoints (fun b => b.endpoints.symm)
  have hx := endpoints h.1; have hy := endpoints k.1
  have xl : F.f x = F.c := by
    change x ∈ {v | F.f v = F.c}
    rw [← F.line_eq]
    exact h.1.1
  have yl : F.f y = F.c := by
    change y ∈ {v | F.f v = F.c}
    rw [← F.line_eq]
    exact k.1.1
  apply F.frame.inj_on_line xl yl
  rcases h.2.2 with h|h <;> rcases k.2.2 with k|k
  · exact h.unique k hx hy
  · exact (h.switch.endpoints.2 k.switch.endpoints.1).elim
  · exact (k.switch.endpoints.2 h.switch.endpoints.1).elim
  · exact h.unique k hx.symm hy.symm

private theorem switch_data {f g : Point →ₗ[ℝ] ℝ} {c b : ℝ} (nf : f≠0) (ng : g≠0)
    (C : CutChart f c) (G : CutChart g b) (sw : Bool) {x : Point}
    (fx : f x=c) (gx : g x=b) (ax : G.axis x=C.axis x)
    (has : BankSwitch (EdgeIndex.intervals (d:=d) C nf)
      (EdgeIndex.intervals (d:=d) G ng) (fun i => tagOf sw i.val.2) (C.axis x)) :
    SideSwitch d sw x ∧ (∃ k,x∈(d.pieces k).vertices) ∧
      ∃ j : EdgeIndex d g b, x∈openSegment ℝ j.left j.right ∧ j.val.1∈passingTiles d x := by
  obtain ⟨⟨j,lo,hi⟩,move⟩ := has
  rw [← ax] at lo hi
  obtain ⟨mid,pas⟩ := EdgeIndex.flat_at G ng j gx lo hi
  have witness (i k : EdgeIndex d f c) (y z : Point) (yes : tagOf sw i.val.2=A) (no : tagOf sw k.val.2≠A)
      (iy : Leaves (d.pieces i.val.1) i.val.2 x y) (kz : Leaves (d.pieces k.val.1) k.val.2 x z)
      (fy : f y=c) (fz : f z=c) (ne : C.axis y-C.axis x≠0)
      (sign : (C.axis z-C.axis x)/(C.axis y-C.axis x) < 0) :
      SideSwitch d sw x ∧ ∃ k,x∈(d.pieces k).vertices := by
    have eq := C.scale fx fy fz ne
    have mem := ends_members (d.pieces i.val.1) i.val.2
    have here : x∈(d.pieces i.val.1).vertices := iy.elim (fun t => t.1 ▸ mem.1) (fun t => t.2 ▸ mem.2)
    exact ⟨⟨⟨_,pas⟩,i.val.1,k.val.1,i.val.2,k.val.2,y,z,-((C.axis z-C.axis x)/(C.axis y-C.axis x)),yes,no,
      iy,kz,neg_pos.mpr sign,by simpa using eq⟩,i.val.1,here⟩
  have sol : SideSwitch d sw x ∧ ∃ k,x∈(d.pieces k).vertices := by
    rcases move with ⟨⟨i,e,yes⟩,⟨k,q,no⟩⟩|⟨⟨i,e,yes⟩,⟨k,q,no⟩⟩
    · obtain ⟨y,ey,fy,yl⟩ := (EdgeIndex.from_boundary C nf i fx).2 e
      obtain ⟨z,ez,fz,zg⟩ := (EdgeIndex.from_boundary C nf k fx).1 q
      exact witness i k y z yes no ey ez fy fz (sub_ne_zero.mpr yl.ne) (div_neg_of_pos_of_neg (sub_pos.mpr zg) (sub_neg.mpr yl))
    · obtain ⟨y,ey,fy,yg⟩ := (EdgeIndex.from_boundary C nf i fx).1 e
      obtain ⟨z,ez,fz,zl⟩ := (EdgeIndex.from_boundary C nf k fx).2 q
      exact witness i k y z yes no ey ez fy fz (sub_ne_zero.mpr yg.ne') (div_neg_of_neg_of_pos (sub_neg.mpr zl) (sub_pos.mpr yg))
  exact ⟨sol.1,sol.2,j,mid,pas⟩

/-- Terminal geometry in canonical line coordinates, invariant under
interchanging the banks and reversing the direction of travel. -/
theorem terminal {sw : Bool} {x z : Point} (r : F.Route sw x z) :
    SideSwitch d sw z ∧ (∃ k,z∈(d.pieces k).vertices) ∧
      ∃ (g : Point →ₗ[ℝ] ℝ) (b : ℝ) (_ : g≠0), line={v | g v=b} ∧
        ∃ j : EdgeIndex d g b,z∈openSegment ℝ j.left j.right ∧ j.val.1∈passingTiles d z := by
  have atZ : F.f z=F.c := by
    change z ∈ {v | F.f v = F.c}
    rw [← F.line_eq]
    exact r.2.1
  have revLine : line={v | (-F.f) v= -F.c} := by simpa using F.line_eq
  rcases r.2.2 with h|h
  · obtain ⟨s,v,j,m,p⟩ := switch_data F.nf (neg_ne_zero.mpr F.nf) F.frame F.frame.opposite sw
      atZ (congrArg Neg.neg atZ) rfl h.switch
    exact ⟨s,v,-F.f,-F.c,neg_ne_zero.mpr F.nf,revLine,j,m,p⟩
  · obtain ⟨s,v,j,m,p⟩ := switch_data (neg_ne_zero.mpr F.nf) F.nf F.frame.opposite F.frame sw
      (congrArg Neg.neg atZ) atZ rfl h.switch
    exact ⟨s,v,F.f,F.c,F.nf,F.line_eq,j,m,p⟩

end LineFrame

def StartsAt {n : ℕ} (d : RealDissection n) (sw : Bool) (x : Point) : Prop :=
  ∃ L : CutLine d,L.chart.Starts sw x

def IsRoute {n : ℕ} (d : RealDissection n) (sw : Bool) (x y : Point) : Prop :=
  ∃ L : CutLine d,L.chart.Route sw x y

theorem IsRoute.unique_source {n : ℕ} {d : RealDissection n} {sw : Bool} {x y z : Point}
    (one : IsRoute d sw x z) (two : IsRoute d sw y z) : x=y := by
  obtain ⟨L,h⟩ := one; obtain ⟨K,g⟩ := two
  obtain ⟨_,v,f,c,nf,LF,i,mid,p⟩ := L.chart.terminal h
  obtain ⟨_,_,f',c',nf',KF,j,_,q⟩ := K.chart.terminal g
  have zl : z∈L.val := h.2.1
  have zk : z∈K.val := g.2.1
  have lf : f z = c := by
    change z ∈ {v | f v = c}
    rwa [← LF]
  have kf : f' z = c' := by
    change z ∈ {v | f' v = c'}
    rwa [← KF]
  have eq := terminal_line_unique v nf nf' i j mid lf kf p q
  have lk : L=K := Subtype.ext (LF.trans (eq.trans KF.symm))
  subst K; exact L.chart.unique_source h g

end RegularPolygonTiling.MismatchRouting
