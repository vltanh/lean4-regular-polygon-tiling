module

public import RegularPolygonTiling.LineFrames

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Fan Set Label CutIntervals

def apexOf (t : Triangle) : Label → Point
  | A => t.p | B => t.q | C => t.r

private theorem end_distinct (t : Triangle) (ht : t.nondegenerate) (l : Label) :
    fromEnd t l≠toEnd t l := by
  have ne : t.cross≠0 := sub_ne_zero.mpr ht
  cases l <;> dsimp [fromEnd,toEnd] <;> intro e <;> unfold Triangle.cross at ne <;> rw [e] at ne <;> apply ne <;> ring

theorem Leaves.ne {t : Triangle} (ht : t.nondegenerate) {l : Label} {x y : Point} (e : Leaves t l x y) : x≠y := by
  have ne := end_distinct t ht l
  rcases e with ⟨a,b⟩|⟨b,a⟩ <;> rw [a,b] at ne <;> tauto

theorem Leaves.members {t : Triangle} {l : Label} {x y : Point} (e : Leaves t l x y) : x∈t.vertices ∧ y∈t.vertices := by
  have h := ends_members t l
  rcases e with ⟨a,b⟩|⟨b,a⟩ <;> rw [a,b] at h <;> tauto

private theorem vertices_support (t : Triangle) (f : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (sup : ∀ z∈t.vertices, f z ≤ c) : ∀ z∈t.region, f z ≤ c := by
  apply convexHull_min sup
  intro u hu v hv a b ap bp sum
  change f (a • u+b • v) ≤ c
  change f u ≤ c at hu; change f v ≤ c at hv
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hu ap,mul_le_mul_of_nonneg_left hv bp,
    show a*c+b*c=c by rw [← add_mul,sum,one_mul]]

theorem bankside_choice (t : Triangle) (l : Label) (f : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (a : f (fromEnd t l)=c) (b : f (toEnd t l)=c) :
    BankSide t l f c ∨ BankSide t l (-f) (-c) := by
  by_cases h : f (apexOf t l) ≤ c
  · left; refine ⟨a,b,vertices_support t f c ?_⟩
    cases l <;> intro z hz <;>
      simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] at hz <;>
      dsimp [fromEnd,toEnd,apexOf] at a b h <;> rcases hz with e|e|e <;> rw [e] <;> linarith
  · right; refine ⟨congrArg Neg.neg a,congrArg Neg.neg b,vertices_support t (-f) (-c) ?_⟩
    cases l <;> intro z hz <;> change -(f z)≤ -c <;>
      simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] at hz <;>
      dsimp [fromEnd,toEnd,apexOf] at a b h <;> rcases hz with e|e|e <;> rw [e] <;> linarith

theorem strict_bank {n : ℕ} {d : RealDissection n} {f : Point →ₗ[ℝ] ℝ} {c : ℝ}
    (nf : f≠0) {i : Fin d.count} {l : Label} (h : BankSide (d.pieces i) l f c) :
    ∃ w∈polygon n,f w < c := by
  by_contra! neg
  have eq (w : Point) (hw : w∈(d.pieces i).vertices) : f w=c := by
    have ht := subset_convexHull ℝ _ hw
    have hp : w∈polygon n := d.covers ▸ mem_iUnion.mpr ⟨i,ht⟩
    exact le_antisymm (h.2.2 _ ht) (neg _ hp)
  exact line_not_all_vertices _ (EdgeIndex.nd d i) f nf c
    ⟨eq _ (by simp [Triangle.vertices]),eq _ (by simp [Triangle.vertices]),eq _ (by simp [Triangle.vertices])⟩

private theorem positive_overlap {x y z : Point} (xy : x≠y) {r : ℝ} (rp : 0 < r)
    (along : z-x=r • (y-x)) : ∃ w,w≠x ∧ w∈segment ℝ x y ∧ w∈segment ℝ x z := by
  have sub (a b : Point) (q : ℝ) (qp : 0 < q) (ql : q ≤ 1) (eq : b-x=q • (a-x)) : b∈segment ℝ x a := by
    rw [segment_eq_image_lineMap]
    refine ⟨q,⟨qp.le,ql⟩,?_⟩
    rw [AffineMap.lineMap_apply_module',← eq]; abel
  rcases le_or_gt r 1 with sm|big
  · have nz : z≠x := by
      intro eq; rw [eq,sub_self] at along
      exact (smul_ne_zero rp.ne' (sub_ne_zero.mpr xy.symm)) along.symm
    exact ⟨z,nz,sub y z r rp sm along,right_mem_segment _ _ _⟩
  · have rev : y-x=r⁻¹ • (z-x) := by rw [along,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
    exact ⟨y,xy.symm,right_mem_segment _ _ _,sub z y _ (inv_pos.mpr rp) (by rw [← one_div]; exact (div_le_one rp).mpr big.le) rev⟩

private theorem banks_opposed {n : ℕ} (d : RealDissection n) {i j : Fin d.count} {l k : Label} {x y z : Point}
    (labels : l≠k) (e : Leaves (d.pieces i) l x y) (q : Leaves (d.pieces j) k x z)
    {r : ℝ} (rp : 0 < r) (ray : z-x=r • (y-x)) (f : Point →ₗ[ℝ] ℝ) (nf : f≠0) (c : ℝ)
    (fx : f x=c) (fy : f y=c) (fz : f z=c) :
    (BankSide (d.pieces i) l f c ∧ BankSide (d.pieces j) k (-f) (-c)) ∨
    (BankSide (d.pieces i) l (-f) (-c) ∧ BankSide (d.pieces j) k f c) := by
  have lineEnds {t : Triangle} {l : Label} {y : Point} (e : Leaves t l x y) (fy : f y=c) :
      f (fromEnd t l)=c ∧ f (toEnd t l)=c := by rcases e with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> tauto
  obtain ⟨la,lb⟩ := lineEnds e fy; obtain ⟨ka,kb⟩ := lineEnds q fz
  obtain ⟨w,wx,wy,wz⟩ := positive_overlap (e.ne (EdgeIndex.nd d i)) rp ray
  have xs := subset_convexHull ℝ _ e.members.1
  have xt := subset_convexHull ℝ _ q.members.1
  have ws := (convex_convexHull ℝ _).segment_subset xs (subset_convexHull ℝ _ e.members.2) wy
  have wt := (convex_convexHull ℝ _).segment_subset xt (subset_convexHull ℝ _ q.members.2) wz
  have no {g : Point →ₗ[ℝ] ℝ} {b : ℝ} (ng : g≠0) (hi : BankSide (d.pieces i) l g b) (hj : BankSide (d.pieces j) k g b)
      (gx : g x=b) (gy : g y=b) : False := by
    let ei : EdgeIndex d g b := ⟨(i,l),hi⟩
    let ej : EdgeIndex d g b := ⟨(j,k),hj⟩
    have ij : i≠j := by intro eq; exact labels (congrArg (fun e : EdgeIndex d g b => e.val.2)
      (EdgeIndex.tile_injective ng (show ei.val.1=ej.val.1 from eq)))
    have wg : g w=b := by
      obtain ⟨a,_,eq⟩ := (segment_eq_image_lineMap ℝ x y) ▸ wy
      rw [← eq,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,gx,gy]; ring
    exact wx (shared_face_subsingleton _ _ (EdgeIndex.nd d i) (EdgeIndex.nd d j) (d.disjoint i j ij)
      g ng b hi.2.2 hj.2.2 ⟨⟨ws,wt⟩,wg⟩ ⟨⟨xs,xt⟩,gx⟩)
  rcases bankside_choice _ _ f c la lb with iL|iR <;> rcases bankside_choice _ _ f c ka kb with jL|jR
  · exact (no nf iL jL fx fy).elim
  · exact Or.inl ⟨iL,jR⟩
  · exact Or.inr ⟨iR,jL⟩
  · exact (no (neg_ne_zero.mpr nf) iR jR (congrArg Neg.neg fx) (congrArg Neg.neg fy)).elim

/-- A pair of mismatched tile-edge rays yields a source in the common
coordinate system chosen for its unoriented physical line. -/
theorem source_from_mismatch {n : ℕ} (d : RealDissection n) (sw : Bool) (x : Point)
    (h : SharedMismatch d sw x) : StartsAt d sw x := by
  classical
  obtain ⟨i,j,l,k,y,z,r,yes,no,ey,ez,rp,along⟩ := h
  have lk : l≠k := by rintro rfl; exact no yes
  have xy := ey.ne (EdgeIndex.nd d i)
  obtain ⟨θ,a,ap,v⟩ := LocalAngles.polar (y-x) (sub_ne_zero.mpr xy.symm)
  let f := lineNormal θ
  let c := f x
  have fy : f y=c := by
    have e := congrArg f v
    rw [map_sub,map_smul,smul_eq_mul] at e
    have zero : f (Fan.ray θ)=0 := by dsimp [f,lineNormal,Fan.dot,Fan.ray]; ring
    rw [zero,mul_zero] at e; exact sub_eq_zero.mp e
  have fz : f z=c := by
    have e := congrArg f along
    rw [map_sub,map_smul,map_sub,fy,show f x=c from rfl,sub_self,smul_zero] at e
    exact sub_eq_zero.mp e
  have nf : f≠0 := lineNormal_ne θ
  have opposite := banks_opposed d lk ey ez rp along f nf c rfl fy fz
  have ext : (∃ w∈polygon n,c < f w) ∧ (∃ w∈polygon n,f w < c) := by
    rcases opposite with ⟨pl,pr⟩|⟨pr,pl⟩ <;> refine ⟨?_,strict_bank nf pl⟩ <;>
      obtain ⟨w,hw,high⟩ := strict_bank (neg_ne_zero.mpr nf) pr <;> exact ⟨w,hw,neg_lt_neg_iff.mp high⟩
  let L : CutLine d := ⟨{w | f w=c},⟨⟨f,nf,c,polarChart θ c,rfl,ext.1,ext.2⟩⟩⟩
  let F := L.chart
  have membership {w : Point} (fw : f w=c) : F.f w=F.c := by
    change w ∈ {v | F.f v = F.c}
    rw [← F.line_eq]
    exact fw
  have fx' := membership (w:=x) rfl
  have fy' := membership fy; have fz' := membership fz
  have opposite' := banks_opposed d lk ey ez rp along F.f F.nf F.c fx' fy' fz'
  have dy : F.frame.axis y≠F.frame.axis x := by intro eq; exact xy.symm (F.frame.inj_on_line fy' fx' eq)
  have rel := congrArg F.frame.axis along
  rw [map_sub,map_smul,map_sub,smul_eq_mul] at rel
  have finish (i : Fin d.count) (l : Label) {g : Point →ₗ[ℝ] ℝ} {b : ℝ} (ng : g≠0) (C : CutChart g b)
      (bank : BankSide (d.pieces i) l g b) (u : Point) (e : Leaves (d.pieces i) l x u)
      (coord : C.axis=F.frame.axis) :
      let p : EdgeIndex d g b := ⟨(i,l),bank⟩
      (F.frame.axis x < F.frame.axis u → (EdgeIndex.intervals C ng).lo p=F.frame.axis x) ∧
      (F.frame.axis u < F.frame.axis x → (EdgeIndex.intervals C ng).flip.lo p= -F.frame.axis x) := by
    dsimp only
    change (_ → min (C.axis (fromEnd _ _)) (C.axis (toEnd _ _))=_) ∧
      (_ → -(max (C.axis (fromEnd _ _)) (C.axis (toEnd _ _)))=_)
    rw [coord]
    rcases e with ⟨e,h⟩|⟨e,h⟩
    · rw [e,h]
      exact ⟨fun lt => min_eq_left lt.le,fun lt => congrArg Neg.neg (max_eq_left lt.le)⟩
    · rw [e,h]
      exact ⟨fun lt => min_eq_right lt.le,fun lt => congrArg Neg.neg (max_eq_right lt.le)⟩
  refine ⟨L,show x∈L.val from rfl,?_⟩
  rcases opposite' with ⟨bank1,bank2⟩|⟨bank1,bank2⟩
  · left
    let i' : EdgeIndex d F.f F.c := ⟨(i,l),bank1⟩
    let j' : EdgeIndex d (-F.f) (-F.c) := ⟨(j,k),bank2⟩
    have a := finish i l F.nf F.frame bank1 y ey rfl
    have b := finish j k (neg_ne_zero.mpr F.nf) F.frame.opposite bank2 z ez rfl
    rcases lt_or_gt_of_ne dy with neg|pos
    · exact Or.inr ⟨i',j',a.2 neg,b.2 (by nlinarith [mul_neg_of_pos_of_neg rp (sub_neg.mpr neg)]),yes,no⟩
    · exact Or.inl ⟨i',j',a.1 pos,b.1 (by nlinarith [mul_pos rp (sub_pos.mpr pos)]),yes,no⟩
  · right
    let i' : EdgeIndex d (-F.f) (-F.c) := ⟨(i,l),bank1⟩
    let j' : EdgeIndex d F.f F.c := ⟨(j,k),bank2⟩
    have a := finish i l (neg_ne_zero.mpr F.nf) F.frame.opposite bank1 y ey rfl
    have b := finish j k F.nf F.frame bank2 z ez rfl
    rcases lt_or_gt_of_ne dy with neg|pos
    · exact Or.inr ⟨i',j',a.2 neg,b.2 (by nlinarith [mul_neg_of_pos_of_neg rp (sub_neg.mpr neg)]),yes,no⟩
    · exact Or.inl ⟨i',j',a.1 pos,b.1 (by nlinarith [mul_pos rp (sub_pos.mpr pos)]),yes,no⟩

end RegularPolygonTiling.MismatchRouting
