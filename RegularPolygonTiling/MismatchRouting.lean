module

public import RegularPolygonTiling.RegularDefects
public import RegularPolygonTiling.BoundaryIntervals

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
namespace MismatchRouting

/-- The three labels, in the order used to orient tile sides. The marked side
is opposite A, independently of the sizes of the three angles. -/
inductive Label | A | B | C deriving DecidableEq

instance : Fintype Label where
  elems := {.A, .B, .C}
  complete x := by cases x <;> simp

open Label

/-- A triangle supported on an oriented segment, named by the labels at its
left endpoint, right endpoint, and apex in that order. -/
inductive Supported | ABC | ACB | BAC | BCA | CAB | CBA deriving DecidableEq

instance : Fintype Supported where
  elems := {.ABC, .ACB, .BAC, .BCA, .CAB, .CBA}
  complete x := by cases x <;> simp

def Supported.left : Supported → Label
  | .ABC | .ACB => A
  | .BAC | .BCA => B
  | .CAB | .CBA => C

def Supported.right : Supported → Label
  | .BAC | .CAB => A
  | .ABC | .CBA => B
  | .ACB | .BCA => C

def Supported.apex : Supported → Label
  | .BCA | .CBA => A
  | .ACB | .CAB => B
  | .ABC | .BAC => C

/-- The supported side points forward when its endpoint labels are in the
order A < B < C. -/
def Supported.forward : Supported → Bool
  | .ABC | .ACB | .BCA => true
  | .BAC | .CAB | .CBA => false

def marked (x y : Label) : Bool := decide (x≠A ∧ y≠A)

/-- An intervening third triangle, with vertex at the junction. The three
vertex labels occur once each and the two interior rays match in side type. -/
def Fits (s t mid : Supported) : Prop :=
  s.right≠t.left ∧ s.right≠mid.apex ∧ t.left≠mid.apex ∧
  marked s.right s.apex = marked mid.apex mid.left ∧
  marked t.left t.apex = marked mid.apex mid.right
instance (s t m : Supported) : Decidable (Fits s t m) := by unfold Fits; infer_instance

/-- A normal boundary vertex with matching interior rays propagates the
side orientation. This explicitly covers the six orderings of each triangle. -/
theorem preserves_orientation : ∀ s t m, Fits s t m → s.forward=t.forward := by decide

/-- At a normal half-turn, a change of marked status between the two outer
rays forces a mismatched interior ray. This is also the routing rule at an
interior T-junction. -/
theorem mismatch_at_normal :
    ∀ s t m, Fits s t m → marked s.left s.right=marked t.left t.right := by decide

/-- For an unpaired, obtuse corner the endpoint tile has label C. At an
acute-turn corner the two angles are A and B. A tile with label B there
has its marked side on the boundary when the interior ray matches. -/
def Start (acute : Bool) (t : Supported) : Prop :=
  if acute then t.left=A ∨ (t.left=B ∧ t.right=C) else t.left=C

def Finish (acute : Bool) (t : Supported) : Prop :=
  if acute then t.right=A ∨ (t.right=B ∧ t.left=C) else t.right=C

instance (v : Bool) (s : Supported) : Decidable (Start v s) := by unfold Start; infer_instance
instance (v : Bool) (s : Supported) : Decidable (Finish v s) := by unfold Finish; infer_instance

theorem start_orientation : ∀ v s, Start v s → s.forward=v := by decide
theorem finish_orientation : ∀ v s, Finish v s → s.forward=(!v) := by decide

/-- A clean side between two normal polygon corners is impossible. -/
theorem boundary_propagation (acute : Bool) (s t : Supported) (start : Start acute s)
    (finish : Finish acute t)
    (path : Relation.ReflTransGen (fun x y => ∃ z, Fits x y z) s t) : False := by
  have step : s.forward=t.forward := by
    clear finish
    induction path with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨m,hm⟩ := h
      exact ih.trans (preserves_orientation _ _ m hm)
  rw [start_orientation _ _ start,finish_orientation _ _ finish] at step
  cases acute <;> contradiction

/-- A pure run of marked sides cannot finish at an endpoint common to the
opposing chain while the latter contains an unmarked tile side. -/
theorem no_common_end {a b c : ℝ} (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (extreme : ¬ InSideCone a b c) (k j u v : ℕ) (positive : 0 < u+v) :
    (k:ℝ)*a ≠ (j:ℝ)*a+(u:ℝ)*b+(v:ℝ)*c := by
  intro eq
  have uv : 0 < (u:ℝ)*b+(v:ℝ)*c := by
    rcases Nat.eq_zero_or_pos u with z|p
    · subst u
      have hv : 0 < v := by omega
      positivity
    · positivity
  have kj : j < k := by
    by_contra! le
    have ii : (k:ℝ) ≤ j := by exact_mod_cast le
    linarith [mul_le_mul_of_nonneg_right ii ap.le]
  let D : ℚ := (k:ℚ)-j
  have Dp : 0 < D := sub_pos.mpr (by exact_mod_cast kj)
  have dd : (D:ℝ)=(k:ℝ)-j := by simp [D]
  apply extreme
  refine ⟨(u:ℚ)/D,(v:ℚ)/D,div_nonneg (by positivity) Dp.le,
    div_nonneg (by positivity) Dp.le,?_⟩
  push_cast
  field_simp [show (D:ℝ)≠0 by exact_mod_cast Dp.ne']
  rw [dd]; linear_combination eq

/-- A directed route ending off the boundary can be charged against an
exceptional vertex whenever no route continues. The boundary can have at
most as many sources or exceptional vertices as there are exceptions in total. -/
theorem boundary_charges {ι : Type*} (V B D : Finset ι) (bd : B⊆V) (exc : D⊆V)
    (incoming outgoing : ι → ℕ)
    (balance : ∑ x∈V,incoming x = ∑ x∈V,outgoing x)
    (uniqueEnd : ∀ x∈V, incoming x ≤ 1)
    (offBoundary : ∀ x∈B, incoming x=0)
    (continues : ∀ x∈V, x∉D → incoming x ≤ outgoing x) :
    ∃ S : Finset ι, S⊆B ∧ S.card ≤ D.card ∧
      ∀ x∈B, x∉S → x∉D ∧ outgoing x=0 := by
  classical
  let S := B.filter fun x => x∈D ∨ outgoing x≠0
  have ms (x : ι) : x∈S ↔ x∈B ∧ (x∈D ∨ outgoing x≠0) := Finset.mem_filter
  have sb : S⊆B := Finset.filter_subset _ _
  have indicator (T : Finset ι) (sub : T⊆V) :
      (∑ x∈V, if x∈T then 1 else 0) = T.card := by
    have filt : V.filter (fun x => x∈T)=T := by
      ext x; simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rw [← Finset.sum_filter,filt]; simp
  have cmp : (∑ x∈V, ((if x∈S then 1 else 0)+incoming x)) ≤
      ∑ x∈V, ((if x∈D then 1 else 0)+outgoing x) := by
      apply Finset.sum_le_sum
      intro x hv
      by_cases xs : x∈S
      · obtain ⟨xb,xd|xo⟩ := (ms x).mp xs
        · simp [xs,xd,offBoundary x xb]
        · have z := offBoundary x xb
          split_ifs <;> omega
      · by_cases xd : x∈D
        · have hi := uniqueEnd x hv
          simp [xs,xd]; omega
        · simpa [xs,xd] using continues x hv xd
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,indicator S (sb.trans bd),indicator D exc,balance] at cmp
  refine ⟨S,sb,by omega,?_⟩
  intro x xb xs
  have nh : ¬(x∈D ∨ outgoing x≠0) := fun h => xs ((ms x).mpr ⟨xb,h⟩)
  rcases not_or.mp nh with ⟨xd,xo⟩
  exact ⟨xd,not_not.mp xo⟩

/-- If every polygon side has a charge and each point belongs to at most two
sides, at least three charged points are needed for an allowed order. -/
theorem sides_need_three {ι : Type*} [DecidableEq ι] (n : ℕ) (hn : AllowedOrder n) (S : Finset ι)
    (side : Fin n → Finset ι) (meets : ∀ i, ∃ x∈S, x∈side i)
    (two : ∀ x∈S, (Finset.univ.filter fun i => x∈side i).card ≤ 2) : 3 ≤ S.card := by
  classical
  have nz (i : Fin n) : 1 ≤ (S.filter fun x => x∈side i).card := by
    obtain ⟨x,xs,xi⟩ := meets i
    exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨xs,xi⟩⟩
  have sum (T : Finset ι) (i : Fin n) :
      (T.filter fun x => x∈side i).card = ∑ x∈T, if x∈side i then 1 else 0 := by
    rw [← Finset.sum_filter]; simp
  have count (x : ι) : (∑ i : Fin n, if x∈side i then 1 else 0) =
      (Finset.univ.filter fun i => x∈side i).card := by rw [← Finset.sum_filter]; simp
  have env : n ≤ S.card*2 := calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, (S.filter fun x => x∈side i).card := Finset.sum_le_sum (fun i _ => nz i)
    _ = ∑ x∈S, (∑ i : Fin n, if x∈side i then 1 else 0) := by simp only [sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _x∈S, 2 := Finset.sum_le_sum (fun x hx => (count x).le.trans (two x hx))
    _ = S.card*2 := by simp
  obtain ⟨_,_,_,_⟩ := hn
  omega

/-- Ordered boundary fans at the two endpoints and the transitions of one
actual side partition. A charge records either an exception or a route
starting at that point. -/
structure SideFans {m : ℕ} (pieces : Fin m → Triangle) (a b : Point) (charge : Point → Prop) where
  part : ChordPartition pieces a b
  acute : Bool
  label : Fin m → Supported
  start : ∀ i, part.lo i < part.hi i → part.lo i=0 → charge a ∨ Start acute (label i)
  finish : ∀ i, part.lo i < part.hi i → part.hi i=1 → charge b ∨ Finish acute (label i)
  inner : ∀ i j, part.lo i < part.hi i → part.lo j < part.hi j → i≠j → part.hi i=part.lo j →
    charge (AffineMap.lineMap a b (part.hi i)) ∨ ∃ m, Fits (label i) (label j) m

/-- Every actual side with ordered local fans contains a charge. The
interval successor argument works for an arbitrary number of boundary tiles. -/
theorem SideFans.meets {m : ℕ} {p : Fin m → Triangle} {a b : Point} {q : Point → Prop}
    (f : SideFans p a b q) : ∃ x∈segment ℝ a b, q x := by
  rcases f.part.marked_endpoint (fun i => (f.label i).forward=f.acute) with first|last|inner
  · obtain ⟨i,hi,z,neg⟩ := first
    rcases f.start i hi z with charged|st
    · exact ⟨a,left_mem_segment ℝ a b,charged⟩
    · exact (neg (start_orientation _ _ st)).elim
  · obtain ⟨i,hi,z,dir⟩ := last
    rcases f.finish i hi z with charged|fin
    · exact ⟨b,right_mem_segment ℝ a b,charged⟩
    · have eq := dir.symm.trans (finish_orientation _ _ fin)
      have opposite : ∀ b : Bool, b ≠ !b := by decide
      exact (opposite f.acute eq).elim
  · obtain ⟨i,j,hi,hj,ne,adj,di,dj⟩ := inner
    rcases f.inner i j hi hj ne adj with charged|⟨m,hm⟩
    · refine ⟨_,?_,charged⟩
      rw [segment_eq_image_lineMap]
      have bo := f.part.bounds i hi.le
      exact ⟨_,⟨bo.1.trans hi.le,bo.2⟩,rfl⟩
    · exact (dj ((preserves_orientation _ _ m hm).symm.trans di)).elim

end MismatchRouting

open Fan MismatchRouting

/-- Scalar degree and ordered fan data extracted from the marked-side graph.
This interface names the remaining geometric construction. -/
structure ExtremalRoutes {n : ℕ} (d : RealDissection n) (D : Finset Point) where
  incoming : Point → ℕ
  outgoing : Point → ℕ
  balance : (∑ x∈tilingVertices n d.pieces, incoming x) = ∑ x∈tilingVertices n d.pieces, outgoing x
  atMostOne : ∀ x∈tilingVertices n d.pieces, incoming x ≤ 1
  boundary : ∀ x∈tilingVertices n d.pieces, (incidentPolygonSides n x).Nonempty → incoming x=0
  continues : ∀ x∈tilingVertices n d.pieces, x∉D → incoming x ≤ outgoing x
  fans : ∀ i : Fin n, SideFans d.pieces (vertex n i.val) (vertex n (i.val+1))
    (fun x => x∈tilingVertices n d.pieces ∧ (x∈D ∨ outgoing x≠0))

/-- The route and fan data are incompatible with the two-defect budget. -/
theorem no_extremal_routes {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (D : Finset Point) (dsub : D⊆tilingVertices n d.pieces) (cap : D.card ≤ 2) :
    ¬ Nonempty (ExtremalRoutes d D) := by
  classical
  rintro ⟨R⟩
  let V := tilingVertices n d.pieces
  let B := V.filter fun x => (incidentPolygonSides n x).Nonempty
  have bsub : B⊆V := Finset.filter_subset _ _
  obtain ⟨S,sb,sc,clear⟩ := boundary_charges V B D bsub dsub R.incoming R.outgoing
    R.balance R.atMostOne (fun x hx => R.boundary x (bsub hx) (Finset.mem_filter.mp hx).2) R.continues
  let seg (i : Fin n) := segment ℝ (vertex n i.val) (vertex n (i.val+1))
  let side (i : Fin n) := V.filter (fun x => x∈seg i)
  have meet (i : Fin n) : ∃ x∈S, x∈side i := by
    obtain ⟨x,on,xv,charged⟩ := (R.fans i).meets
    have xi : i∈incidentPolygonSides n x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩
    have xb : x∈B := Finset.mem_filter.mpr ⟨xv,i,xi⟩
    refine ⟨x,?_,Finset.mem_filter.mpr ⟨xv,on⟩⟩
    by_contra no
    obtain ⟨xd,xo⟩ := clear x xb no
    exact charged.elim xd (fun h => h xo)
  have mult (x : Point) (hx : x∈S) : (Finset.univ.filter fun i => x∈side i).card ≤ 2 := by
    apply le_trans (Finset.card_le_card (t:=incidentPolygonSides n x) ?_) (polygonSide_multiplicity n hn.1 x)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩
  have := sides_need_three n hn S side meet mult
  omega

/-- The remaining geometric implication for an extremal paired side. The
exceptional set is supplied with its actual corner and noncorner counts. -/
def ExtremalRoutingLaw : Prop :=
  letI := Fan.twoAtLeastTwo
  ∀ n, AllowedOrder n → ∀ d : RealDissection n,
    (∀ j∈tilingVertices n d.pieces, (vertexCounts d.pieces j).p=(vertexCounts d.pieces j).q) →
    let a := sideLength d.prototype.q d.prototype.r
    let b := sideLength d.prototype.r d.prototype.p
    let c := sideLength d.prototype.p d.prototype.q
    (¬ InSideCone a b c ∨ ¬ InSideCone b a c) →
    ∀ D : Finset Point, D⊆tilingVertices n d.pieces → D.card ≤ 2 →
    (∀ x∈polygonCorners n, x∉D →
      (d.prototype.C=2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).r=0) ∨
      (d.prototype.C=1-2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=0 ∧ (vertexCounts d.pieces x).r=1)) →
    (∀ x∈tilingVertices n d.pieces, x∉polygonCorners n → x∉D →
      (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).r) → Nonempty (ExtremalRoutes d D)

theorem regular_metric_of_extremal_routing (routes : ExtremalRoutingLaw) : RegularMetricLaw := by
  classical
  intro n hn d paired
  let a := sideLength d.prototype.q d.prototype.r
  let b := sideLength d.prototype.r d.prototype.p
  let c := sideLength d.prototype.p d.prototype.q
  left
  by_cases ha : InSideCone a b c
  · by_cases hb : InSideCone b a c
    · exact paired_sides_equal_of_cones d hn paired ha hb
    · obtain ⟨D,ds,dc,hk,ho⟩ := regular_exceptional_vertices d hn paired
      exact (no_extremal_routes d hn D ds dc (routes n hn d paired (Or.inr hb) D ds dc hk ho)).elim
  · obtain ⟨D,ds,dc,hk,ho⟩ := regular_exceptional_vertices d hn paired
    exact (no_extremal_routes d hn D ds dc (routes n hn d paired (Or.inl ha) D ds dc hk ho)).elim

end RegularPolygonTiling
