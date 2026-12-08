module

public import RegularPolygonTiling.SourceGeometry

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Fan Set Label CutIntervals

def extremeLength {n : ℕ} (d : RealDissection n) (swap : Bool) : Prop :=
  let a := sideLength d.prototype.q d.prototype.r
  let b := sideLength d.prototype.r d.prototype.p
  ¬ InSideCone (if swap then b else a) (if swap then a else b) (sideLength d.prototype.p d.prototype.q)

namespace LineFrame
variable {n : ℕ} {d : RealDissection n} {L : Set Point} (F : LineFrame d L)

/-- A geometric route starts at each simultaneous mismatch. -/
theorem route_exists {sw : Bool} (ex : extremeLength d sw) {x : Point} (start : F.Starts sw x) :
    ∃ y,F.Route sw x y := by
  classical
  letI : Fintype (EdgeIndex d F.f F.c) := Fintype.ofFinite _
  letI : Fintype (EdgeIndex d (-F.f) (-F.c)) := Fintype.ofFinite _
  let a := sideLength d.prototype.q d.prototype.r
  let b := sideLength d.prototype.r d.prototype.p
  let c := sideLength d.prototype.p d.prototype.q
  obtain ⟨ap,bp,cp,_⟩ := SideRatio.triangle_metric d.prototype d.nd
  let u := if sw then b else a
  let v := if sw then a else b
  have up : 0 < u := by cases sw <;> assumption
  have vp : 0 < v := by cases sw <;> assumption
  have tr (k : Label) : lengthOf a b c k=lengthOf u v c (tagOf sw k) := by cases sw <;> cases k <;> rfl
  have left := fun i => (EdgeIndex.interval_length F.frame F.nf i).trans (tr i.val.2)
  have right := fun i => (EdgeIndex.interval_length F.frame.opposite (neg_ne_zero.mpr F.nf) i).trans (tr i.val.2)
  have eq : F.I.support=F.J.support := by
    rw [EdgeIndex.interval_support,EdgeIndex.interval_support,banks_equal d F.f F.nf F.c F.above F.below]
    rfl
  rcases start.2 with pos|neg
  · obtain ⟨z,h⟩ := pos.route eq u v c up vp cp ex left right
    obtain ⟨i,iz⟩ := h.switch.endpoints.1
    obtain ⟨y,fy,zy,_⟩ := EdgeIndex.at_end F.frame F.nf i z iz
    exact ⟨y,start,by rwa [F.line_eq],Or.inl (by change BankRun _ _ _ _ (F.frame.axis y); rwa [zy])⟩
  · obtain ⟨z,h⟩ := neg.route eq.symm u v c up vp cp ex right left
    obtain ⟨i,iz⟩ := h.switch.endpoints.1
    obtain ⟨y,fy,zy,_⟩ := EdgeIndex.at_end F.frame.opposite (neg_ne_zero.mpr F.nf) i z iz
    have fy' : F.f y=F.c := neg_injective fy
    exact ⟨y,start,by rwa [F.line_eq],Or.inr (by change BankRun _ _ _ _ (F.frame.opposite.axis y); rwa [zy])⟩

/-- An interior-line transition cannot end on an original polygon side.
The outer normal would have to be constant on a line which crosses the
polygon, although all polygon points lie on one side of that normal. -/
theorem avoids_boundary (hn : 3 ≤ n) {sw : Bool} {x z : Point} (r : F.Route sw x z) :
    ¬ (incidentPolygonSides n z).Nonempty := by
  classical
  rintro ⟨j,jz⟩
  have jh := (Finset.mem_filter.mp jz).2
  obtain ⟨ng,sup,face⟩ := polygonSide_exposed n hn j
  rw [← face] at jh
  let g := dot (normal n j.val)
  let b := Real.cos (halfStep n)
  have gz : g z=b := jh.2
  obtain ⟨_,_,q,k,_,line,ed,mid,_⟩ := F.terminal r
  have inpoly (w : Point) (hw : w∈(d.pieces ed.val.1).vertices) : w∈polygon n := by
    rw [← d.covers]
    exact mem_iUnion.mpr ⟨ed.val.1,subset_convexHull ℝ _ hw⟩
  have eu : ed.left∈L := by rw [line]; exact ed.property.1
  have ev : ed.right∈L := by rw [line]; exact ed.property.2.1
  have fu : F.f ed.left=F.c := by
    change ed.left ∈ {p | F.f p=F.c}
    rwa [← F.line_eq]
  have fv : F.f ed.right=F.c := by
    change ed.right ∈ {p | F.f p=F.c}
    rwa [← F.line_eq]
  have tu := ends_members (d.pieces ed.val.1) ed.val.2
  have same := support_line_unique F.f g F.nf ng F.c b ed.left ed.right z ed.distinct mid fu fv
    (sup _ (inpoly _ tu.1)) (sup _ (inpoly _ tu.2)) gz
  have gu : g ed.left=b := by
    change ed.left ∈ {p | g p=b}
    rwa [← same]
  have gv : g ed.right=b := by
    change ed.right ∈ {p | g p=b}
    rwa [← same]
  obtain ⟨rate,scale⟩ := same_normal F.f g F.nf (ed.left-ed.right) (sub_ne_zero.mpr ed.distinct)
    (by rw [map_sub,fu,fv,sub_self]) (by rw [map_sub,gu,gv,sub_self])
  have zero : rate≠0 := by
    intro zero
    apply ng
    apply LinearMap.ext
    intro p
    change g p=0
    simp [scale p,zero]
  have rb : rate*F.c=b := by rw [← fu,← scale ed.left,gu]
  rcases lt_or_gt_of_ne zero with neg|pos
  · obtain ⟨p,hp,pf⟩ := F.below
    have vals := sup p hp
    change g p ≤ b at vals
    rw [scale p,← rb] at vals
    exact (mul_lt_mul_of_neg_left pf neg).not_ge vals
  · obtain ⟨p,hp,pf⟩ := F.above
    have vals := sup p hp
    change g p ≤ b at vals
    rw [scale p,← rb] at vals
    exact (mul_lt_mul_of_pos_left pf pos).not_ge vals

end LineFrame

theorem out_of_mismatch {n : ℕ} (d : RealDissection n) {sw : Bool} (ex : extremeLength d sw) {x : Point}
    (source : SharedMismatch d sw x) : ∃ y∈tilingVertices n d.pieces, IsRoute d sw x y := by
  obtain ⟨L,h⟩ := source_from_mismatch d sw x source
  obtain ⟨y,route⟩ := L.chart.route_exists ex h
  obtain ⟨_,⟨k,vert⟩,_⟩ := L.chart.terminal route
  exact ⟨y,actual_vertex d vert,L,route⟩

def SideFans.mono {m : ℕ} {p : Fin m → Triangle} {a b : Point} {q q' : Point → Prop}
    (F : SideFans p a b q) (inc : ∀ x,q x→q' x) : SideFans p a b q' where
  part := F.part
  acute := F.acute
  label := F.label
  start i hi z := (F.start i hi z).imp_left (inc a)
  finish i hi z := (F.finish i hi z).imp_left (inc b)
  inner i j hi hj ne adj := (F.inner i j hi hj ne adj).imp_left (inc _)

/-- The directed graph now comes from the actual side overlaps. Only the
local ordering and matching of the normal vertex fans enter as hypotheses. -/
theorem routes_of_local_fans {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n) {sw : Bool}
    (ex : extremeLength d sw) (D : Finset Point)
    (turns : ∀ x∈tilingVertices n d.pieces,x∉D → ¬(incidentPolygonSides n x).Nonempty →
      SideSwitch d sw x → SharedMismatch d sw x)
    (fans : ∀ i : Fin n,SideFans d.pieces (vertex n i.val) (vertex n (i.val+1))
      (fun x => x∈tilingVertices n d.pieces ∧ (x∈D ∨ SharedMismatch d sw x))) : Nonempty (ExtremalRoutes d D) := by
  classical
  let V := tilingVertices n d.pieces
  let into (x : Point) := V.filter fun y => IsRoute d sw y x
  let out (x : Point) := V.filter fun y => IsRoute d sw x y
  have count (p : Point → Prop) : (V.filter p).card=∑ y∈V, if p y then 1 else 0 := by rw [← Finset.sum_filter]; simp
  have unique (x : Point) : (into x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (Finset.mem_filter.mp ha).2.unique_source (Finset.mem_filter.mp hb).2
  have outpos {x : Point} (sx : SharedMismatch d sw x) : 0 < (out x).card := by
    obtain ⟨y,vy,h⟩ := out_of_mismatch d ex sx
    exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨vy,h⟩⟩
  refine ⟨⟨fun x => (into x).card,fun x => (out x).card,?_,fun x _ => unique x,?_,?_,?_⟩⟩
  · change (∑ x∈V, (into x).card)=∑ x∈V,(out x).card
    simp only [into,out,count]; rw [Finset.sum_comm]
  · intro x _ bound
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨L,h⟩ := (Finset.mem_filter.mp hy).2
    exact L.chart.avoids_boundary hn.1 h bound
  · intro x vx nd
    by_cases iz : (into x).card=0
    · simp [iz]
    · obtain ⟨y,ym⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero iz)
      obtain ⟨L,h⟩ := (Finset.mem_filter.mp ym).2
      have out := outpos (turns x vx nd (L.chart.avoids_boundary hn.1 h) (L.chart.terminal h).1)
      exact (unique x).trans out
  · intro i
    exact (fans i).mono (fun x h => ⟨h.1,h.2.imp_right (fun sx => (outpos sx).ne')⟩)

end RegularPolygonTiling.MismatchRouting
