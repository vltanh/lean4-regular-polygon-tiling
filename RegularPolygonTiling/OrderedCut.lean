module

public import RegularPolygonTiling.InternalCut

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Set

/-- Full sides of the tiles on one bank of a cut in a common, increasing
affine coordinate. Intervals may share endpoints. -/
structure CutIntervals (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ
  positive : ∀ i, lo i < hi i
  ordered : ∀ i j, i≠j → hi i ≤ lo j ∨ hi j ≤ lo i

namespace CutIntervals
variable {ι κ : Type*}

def support (I : CutIntervals ι) : Set ℝ := ⋃ i, Icc (I.lo i) (I.hi i)

inductive Chain (I : CutIntervals ι) : ℝ → ℝ → List ι → Prop
  | nil (x : ℝ) : Chain I x x []
  | cons {i : ι} {u : ℝ} {t : List ι} :
      Chain I (I.hi i) u t → Chain I (I.lo i) u (i::t)

theorem Chain.le {I : CutIntervals ι} {a b : ℝ} {w : List ι} (c : Chain I a b w) : a ≤ b := by
  induction c with
  | nil => exact le_rfl
  | cons c ih => exact (I.positive _).le.trans ih

theorem Chain.covers {I : CutIntervals ι} {i : ι} {b : ℝ} {w : List ι}
    (c : Chain I (I.lo i) b (i::w)) : Icc (I.lo i) b ⊆ I.support := by
  have all {u v : ℝ} {l : List ι} (ch : Chain I u v l) : Ioc u v ⊆ I.support := by
    induction ch with
    | nil x => simp
    | @cons j y t tail ih =>
      intro x hx
      rcases le_or_gt x (I.hi j) with near|far
      · exact mem_iUnion.mpr ⟨j,hx.1.le,near⟩
      · exact ih ⟨far,hx.2⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with lo|pos
  · exact mem_iUnion.mpr ⟨i,lo.le,lo ▸ (I.positive i).le⟩
  · exact all c ⟨pos,hx.2⟩

theorem Chain.length {I : CutIntervals ι} {u v : ℝ} {w : List ι}
    (c : Chain I u v w) : (w.map fun i => I.hi i-I.lo i).sum=v-u := by
  induction c with
  | nil => simp
  | cons _ ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem maximal [Fintype ι] (I : CutIntervals ι) (i : ι) :
    ∃ b w, Chain I (I.lo i) b (i::w) ∧ (∃ j,I.hi j=b) ∧ ∀ j,I.lo j≠b := by
  classical
  let rank (k : ι) := (Finset.univ.filter fun j => I.hi k < I.hi j).card
  have desc (i j : ι) (ij : I.hi i < I.hi j) : rank j < rank i := by
    apply Finset.card_lt_card
    refine lt_of_le_of_ne (fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ij.trans (Finset.mem_filter.mp hx).2⟩) ?_
    intro same
    have jm : j∈Finset.univ.filter (fun k => I.hi i < I.hi k) := by simp [ij]
    rw [← same] at jm
    exact (lt_irrefl _ (Finset.mem_filter.mp jm).2)
  generalize eq : rank i=k
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases extend : ∃ j,I.lo j=I.hi i
    · obtain ⟨j,meet⟩ := extend
      obtain ⟨b,w,ch,last,done⟩ := ih (rank j) (eq ▸ desc i j (meet ▸ I.positive j)) j rfl
      exact ⟨b,j::w,.cons (meet ▸ ch),last,done⟩
    · exact ⟨I.hi i,[],.cons (.nil _),⟨i,rfl⟩,by simpa using extend⟩

theorem right_germ [Fintype ι] (I : CutIntervals ι) (x y : ℝ) (xy : x < y)
    (sub : Ioc x y⊆I.support) : ∃ i, I.lo i ≤ x ∧ x < I.hi i := by
  let J := fun i => Icc (I.lo i) (I.hi i) ∩ Ioc x y
  have cov : Ioc x y ⊆ ⋃ i, J i := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hv)
    exact mem_iUnion.mpr ⟨i,hi,hv⟩
  have limit : x∈closure (Ioc x y) := by rw [closure_Ioc xy.ne]; exact ⟨le_rfl,xy.le⟩
  have m := closure_mono cov limit
  rw [closure_iUnion_of_finite] at m
  obtain ⟨i,lim⟩ := mem_iUnion.mp m
  have cl : closure (J i)⊆Icc (I.lo i) (I.hi i) := closure_minimal inter_subset_left isClosed_Icc
  have non : (J i).Nonempty := by
    by_contra no
    have ez := Set.not_nonempty_iff_eq_empty.mp no
    simpa [ez] using lim
  obtain ⟨z,hi,live⟩ := non
  exact ⟨i,(cl lim).1,live.1.trans_le hi.2⟩

private theorem terminal_max [Fintype ι] (I : CutIntervals ι) (a b b' : ℝ) (ab : a ≤ b)
    (last : ∃ i,I.hi i=b) (done : ∀ i,I.lo i≠b) (cover : Icc a b'⊆I.support) : b'≤b := by
  by_contra! lt
  obtain ⟨i,loc,lasts⟩ := right_germ I b b' lt (fun z hz => cover ⟨ab.trans hz.1.le,hz.2⟩)
  obtain ⟨j,hit⟩ := last
  have ne : j≠i := by rintro rfl; rw [hit] at lasts; exact (lt_irrefl _ lasts)
  rcases I.ordered j i ne with gap|gap
  · exact done i (le_antisymm loc (hit ▸ gap))
  · have := I.positive j; linarith

/-- The two banks starting at a common tile endpoint have ordered chains
ending at a common point. Finiteness forces termination and equality of
the closed supports forces the two maximal right endpoints to coincide. -/
theorem paired_chains [Fintype ι] [Fintype κ] (I : CutIntervals ι) (J : CutIntervals κ)
    (same : I.support=J.support) (i : ι) (j : κ) (start : I.lo i=J.lo j) :
    ∃ b u v, Chain I (I.lo i) b (i::u) ∧ Chain J (J.lo j) b (j::v) := by
  obtain ⟨x,u,cu,lu,su⟩ := maximal I i
  obtain ⟨y,v,cv,lv,sv⟩ := maximal J j
  have l : y ≤ x := terminal_max I _ _ _ cu.le lu su (by rw [same,start]; exact cv.covers)
  have r : x ≤ y := terminal_max J _ _ _ cv.le lv sv (by rw [← same,← start]; exact cu.covers)
  exact ⟨x,u,v,cu,(le_antisymm l r) ▸ cv⟩

/-- Arclength inventories on two finite banks give equal-length words for
the route construction; no pre-existing common terminal must be supplied. -/
theorem words_of_cut [Fintype ι] [Fintype κ] (I : CutIntervals ι) (J : CutIntervals κ)
    (same : I.support=J.support) (i : ι) (j : κ) (start : I.lo i=J.lo j)
    (a b c : ℝ) (tag : ι → Label) (other : κ → Label)
    (lens : ∀ k,I.hi k-I.lo k=lengthOf a b c (tag k))
    (leno : ∀ k,J.hi k-J.lo k=lengthOf a b c (other k)) :
    ∃ e u v, Chain I (I.lo i) e (i::u) ∧ Chain J (J.lo j) e (j::v) ∧
      wordLength a b c ((i::u).map tag)=wordLength a b c ((j::v).map other) := by
  obtain ⟨e,u,v,cu,cv⟩ := paired_chains I J same i j start
  have il : (i::u).map (fun k => I.hi k-I.lo k) = ((i::u).map tag).map (lengthOf a b c) := by simp [List.map_map,lens,Function.comp_def]
  have jl : (j::v).map (fun k => J.hi k-J.lo k) = ((j::v).map other).map (lengthOf a b c) := by simp [List.map_map,leno,Function.comp_def]
  have l := cu.length; have r := cv.length
  rw [il,start] at l; rw [jl] at r
  exact ⟨e,u,v,cu,cv,l.trans r.symm⟩

end CutIntervals
end RegularPolygonTiling.MismatchRouting
