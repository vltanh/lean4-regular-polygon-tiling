module

public import RegularPolygonTiling.CleanFans
public import RegularPolygonTiling.CornerFans
public import RegularPolygonTiling.GeometricRoutes

@[expose] public section
noncomputable section

namespace RegularPolygonTiling
open Fan Set
namespace MismatchRouting

/-- Read the labels off the actual boundary intervals. The two end fans come
from the polygon corner angles; at every strict interval join the half-turn
fan supplies either a matching tag or a geometric mismatch. -/
noncomputable def clean_side_fans {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (sw : Bool)
    (paired : ∀ x∈tilingVertices n d.pieces, (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).q)
    (D : Finset Point)
    (corners : ∀ x∈polygonCorners n, x∉D →
      (d.prototype.C=2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).r=0) ∨
      (d.prototype.C=1-2/(n:ℝ) ∧ (vertexCounts d.pieces x).p=0 ∧ (vertexCounts d.pieces x).r=1))
    (others : ∀ x∈tilingVertices n d.pieces, x∉polygonCorners n → x∉D →
      (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).r)
    (k : Fin n) : SideFans d.pieces (vertex n k.val) (vertex n (k.val+1))
      (fun x => x∈tilingVertices n d.pieces ∧ (x∈D ∨ SharedMismatch d sw x)) := by
  classical
  let A := vertex n k.val
  let B := vertex n (k.val+1)
  let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap A B
  obtain ⟨nf,sup,face⟩ := polygonSide_exposed n hn.1 k
  let P : ChordPartition d.pieces A B := Classical.choice (chordPartition_exists d.prototype
    d.nd d.pieces d.congruent d.disjoint d.covers A B (polygonSide_chord n hn.1 k).1 _ nf _ sup face)
  have tagged (i : Fin d.count) : ∃ s : Supported, ∃ z : Point, P.lo i < P.hi i →
      Reads (d.pieces i) sw s (L (P.lo i)) (L (P.hi i)) z := by
    by_cases len : P.lo i < P.hi i
    · obtain ⟨z,e,_⟩ := P.tileEdge i len
      obtain ⟨s,read⟩ := read_exists (d.pieces i) sw e
      exact ⟨s,z,fun _ => read⟩
    · exact ⟨.ABC,0,fun h => (len h).elim⟩
  let tags (i : Fin d.count) := Classical.choose (tagged i)
  let apex (i : Fin d.count) := Classical.choose (Classical.choose_spec (tagged i))
  have read (i : Fin d.count) (h : P.lo i < P.hi i) :
      Reads (d.pieces i) sw (tags i) (L (P.lo i)) (L (P.hi i)) (apex i) :=
    Classical.choose_spec (Classical.choose_spec (tagged i)) h
  have inCorners (j : Fin n) : vertex n j.val∈polygonCorners n :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have ca : A∈polygonCorners n := inCorners k
  have cb : B∈polygonCorners n := by
    by_cases right : k.val+1 < n
    · exact inCorners ⟨_,right⟩
    · change vertex n (k.val+1) ∈ _
      rw [show k.val+1=n by have := k.isLt; omega,vertex_wrap hn.1]
      exact inCorners ⟨0,by have := hn.1; omega⟩
  have va : A∈tilingVertices n d.pieces := Finset.mem_union_left _ ca
  have vb : B∈tilingVertices n d.pieces := Finset.mem_union_left _ cb
  refine ⟨P,decide (d.prototype.C=2/(n:ℝ)),tags,?_,?_,?_⟩
  · intro i len atZero
    by_cases charge : A∈D ∨ SharedMismatch d sw A
    · exact Or.inl ⟨va,charge⟩
    · obtain ⟨nd,clean⟩ := not_or.mp charge
      apply Or.inr
      apply clean_corner_start d hn sw k i (tags i) (apex i) (P.hi i)
        (by simpa only [atZero] using len) (P.bounds i len.le).2 _ clean (paired A va) (corners A ca nd)
      simpa [L,atZero,A,B] using read i len
  · intro i len atOne
    by_cases charge : B∈D ∨ SharedMismatch d sw B
    · exact Or.inl ⟨vb,charge⟩
    · obtain ⟨nd,clean⟩ := not_or.mp charge
      apply Or.inr
      apply clean_corner_finish d hn sw k i (tags i) (apex i) (P.lo i)
        (P.bounds i len.le).1 (by simpa only [atOne] using len) _ clean (paired B vb) (corners B cb nd)
      simpa [L,atOne,A,B] using read i len
  · intro i j li lj ne adj
    apply clean_side_join d hn sw k i j (tags i) (tags j) (apex i) (apex j)
      (P.lo i) (P.hi i) (P.hi j) (P.bounds i li.le).1 li (by rwa [adj]) (P.bounds j lj.le).2 ne
      (read i li) _ paired D others
    rw [adj]
    exact read j lj

end MismatchRouting

/-- The extremal-side directed graph and its boundary charges exist for every
actual dissection with paired incidence counts. -/
theorem geometric_extremal_routing : ExtremalRoutingLaw := by
  classical
  intro n hn d paired
  dsimp only
  intro extreme D _ _ corners others
  have geom (sw : Bool) (ex : MismatchRouting.extremeLength d sw) : Nonempty (ExtremalRoutes d D) := by
    apply MismatchRouting.routes_of_local_fans d hn ex D
    · intro x vx nd nonBoundary switch
      have nc : x∉polygonCorners n := by
        intro hc
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
        apply nonBoundary
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,left_mem_segment ℝ _ _⟩⟩
      exact MismatchRouting.normal_switch_shared d sw x (paired x vx) (others x vx nc nd) switch
    · exact MismatchRouting.clean_side_fans d hn sw paired D corners others
  exact extreme.elim (geom false) (geom true)

theorem regular_metric_law : RegularMetricLaw :=
  regular_metric_of_extremal_routing geometric_extremal_routing

theorem regular_tiling_angle_law : RegularTilingAngleLaw :=
  regular_classification_of_metric regular_metric_law

/-- Regular congruent tilings select the centre-fan shape at every allowed order. -/
theorem regular_center_shape {n : ℕ} (hn : AllowedOrder n) (d : RealDissection n)
    (regular : ¬d.irregular) : d.prototype.angles.Perm (central n) :=
  regular_center_of_metric regular_metric_law hn d regular

end RegularPolygonTiling
