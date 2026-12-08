module

public import RegularPolygonTiling.CornerWinding
public import RegularPolygonTiling.BankPotentials

@[expose] public section
noncomputable section
open scoped Classical
namespace RegularPolygonTiling.CornerWinding
open Set Fan MismatchRouting

def carrier (a b : Point) : Set Point := {w | det (b-a) (w-a)=0}

theorem ends_carrier (a b : Point) : a∈carrier a b ∧ b∈carrier a b := by
  simp [carrier,det] <;> ring

theorem det_reverse (u v : Point) : det u v= -det v u := by dsimp [det]; ring

theorem carrier_reverse (a b : Point) : carrier b a=carrier a b := by
  ext z
  change det (a-b) (z-b)=0 ↔ det (b-a) (z-a)=0
  have eq : det (a-b) (z-b)= -det (b-a) (z-a) := by dsimp [det]; ring
  rw [eq,neg_eq_zero]

theorem carrier_chart (a b : Point) (ne : a≠b) (θ c : ℝ)
    (fa : lineNormal θ a=c) (fb : lineNormal θ b=c) :
    carrier a b={z | lineNormal θ z=c} := by
  have id (u v : Point) : det (ray θ) (u-v)=lineNormal θ u-lineNormal θ v := by
    dsimp [det,ray,lineNormal,dot]; ring
  have par : det (ray θ) (b-a)=0 := by rw [id,fa,fb,sub_self]
  have nz : ray θ≠0 := by
    intro eq
    have f := congrArg Prod.fst eq; have g := congrArg Prod.snd eq
    change Real.cos θ=0 at f; change Real.sin θ=0 at g
    nlinarith [Real.sin_sq_add_cos_sq θ]
  ext z
  change det (b-a) (z-a)=0 ↔ lineNormal θ z=c
  constructor
  · intro flat
    have rev : det (b-a) (ray θ)=0 := by rw [det_reverse,par,neg_zero]
    have zero := parallel_parallel (sub_ne_zero.mpr ne.symm) rev flat
    rwa [id,fa,sub_eq_zero] at zero
  · intro fz
    exact parallel_parallel nz par (by rw [id,fa,fz,sub_self])

theorem has_chart (a b : Point) (ne : a≠b) :
    ∃ θ c : ℝ,carrier a b={w | lineNormal θ w=c} := by
  obtain ⟨θ,r,_,eq⟩ := LocalAngles.polar (b-a) (sub_ne_zero.mpr ne.symm)
  have fb : lineNormal θ b=lineNormal θ a := by
    apply sub_eq_zero.mp
    rw [← map_sub,eq,map_smul,smul_eq_mul]
    dsimp [lineNormal,dot,ray]; ring
  exact ⟨θ,_,carrier_chart a b ne θ _ rfl fb⟩

def sideCarrier (t : Triangle) (l : Label) := carrier (fromEnd t l) (toEnd t l)

def edgeCharge (E : Point→Point→ℝ) (t : Triangle) (l : Label) :=
  orientation t*E (fromEnd t l) (toEnd t l)

private theorem sum_edges (E : Point→Point→ℝ) (t : Triangle) :
    (∑ l : Label,edgeCharge E t l)=current E t := by
  classical
  have all : (Finset.univ : Finset Label)={.A,.B,.C} := by decide
  rw [all]
  simp [edgeCharge,current,fromEnd,toEnd,add_comm,add_assoc,add_left_comm,mul_add]

private theorem gram (θ : ℝ) (u v : Point) :
    det u v=dot (ray θ) u*lineNormal θ v-lineNormal θ u*dot (ray θ) v := by
  dsimp [det,dot,ray,lineNormal]
  linear_combination -(u.1*v.2-u.2*v.1)*(Real.sin_sq_add_cos_sq θ)

private theorem side_cross (t : Triangle) (l : Label) :
    t.cross=det (toEnd t l-fromEnd t l) (apexOf t l-fromEnd t l) := by
  cases l <;> dsimp [Triangle.cross,det,toEnd,fromEnd,apexOf] <;> ring

private def spanValue (θ : ℝ) (ψ : ℝ→ℝ) (t : Triangle) (l : Label) : ℝ :=
  let x := dot (ray θ) (fromEnd t l)
  let y := dot (ray θ) (toEnd t l)
  ψ (max x y)-ψ (min x y)

private theorem charge_on_line (θ c : ℝ) (ψ : ℝ→ℝ) (E : Point→Point→ℝ)
    (t : Triangle) (nd : t.nondegenerate) (l : Label)
    (value : lineNormal θ (fromEnd t l)=c → lineNormal θ (toEnd t l)=c →
      E (fromEnd t l) (toEnd t l)=ψ (dot (ray θ) (toEnd t l))-ψ (dot (ray θ) (fromEnd t l))) :
    (if sideCarrier t l={z | lineNormal θ z=c} then edgeCharge E t l else 0) =
      (if BankSide t l (-lineNormal θ) (-c) then spanValue θ ψ t l else 0)-
      (if BankSide t l (lineNormal θ) c then spanValue θ ψ t l else 0) := by
  classical
  let x := fromEnd t l
  let y := toEnd t l
  let z := apexOf t l
  let f := lineNormal θ
  let g := dot (ray θ)
  have diff : x≠y := Leaves.ne nd (show Leaves t l x y from Or.inl ⟨rfl,rfl⟩)
  have on : sideCarrier t l={v | f v=c} ↔ f x=c ∧ f y=c := by
    constructor
    · intro eq
      have h := ends_carrier x y
      rw [show carrier x y={v | f v=c} from eq] at h
      exact h
    · rintro ⟨a,b⟩; exact carrier_chart x y diff θ c a b
  have zm : z∈t.region := by
    apply subset_convexHull ℝ _
    cases l <;> simp [Triangle.vertices,z,apexOf]
  have nz : t.cross≠0 := sub_ne_zero.mpr nd
  by_cases eq : sideCarrier t l={z | f z=c}
  · obtain ⟨fx,fy⟩ := on.mp eq
    have val := value fx fy
    have area : t.cross=(g y-g x)*(f z-c) := by
      rw [side_cross t l,gram θ]
      change g (y-x)*f (z-x)-f (y-x)*g (z-x)=_
      rw [map_sub,map_sub,map_sub,fx,fy,sub_self,zero_mul,sub_zero]
    have neq : f z≠c := fun h => nz (by rw [area,h,sub_self,mul_zero])
    have ag : g x≠g y := fun h => nz (by rw [area,h,sub_self,zero_mul])
    obtain lower|upper := bankside_choice t l f c fx fy
    · have le := lower.2.2 z zm
      have sg : f z < c := lt_of_le_of_ne le neq
      have ex : ¬BankSide t l (-f) (-c) := by
        intro hi
        exact sg.not_ge (neg_le_neg_iff.mp (hi.2.2 z zm))
      rw [if_pos eq,if_neg ex,if_pos lower,zero_sub]
      change (if 0 < t.cross then 1 else -1)*E x y= -(ψ (max (g x) (g y))-ψ (min (g x) (g y)))
      rcases lt_or_gt_of_ne ag with a|a
      · have neg := mul_neg_of_pos_of_neg (sub_pos.mpr a) (sub_neg.mpr sg)
        rw [area,if_neg (not_lt_of_ge neg.le),val,max_eq_right a.le,min_eq_left a.le]; ring
      · have pos := mul_pos_of_neg_of_neg (sub_neg.mpr a) (sub_neg.mpr sg)
        rw [area,if_pos pos,val,max_eq_left a.le,min_eq_right a.le]; ring
    · have le : c ≤ f z := neg_le_neg_iff.mp (upper.2.2 z zm)
      have sg : c < f z := lt_of_le_of_ne le neq.symm
      have ex : ¬BankSide t l f c := fun lo => sg.not_ge (lo.2.2 z zm)
      rw [if_pos eq,if_pos upper,if_neg ex,sub_zero]
      change (if 0 < t.cross then 1 else -1)*E x y=ψ (max (g x) (g y))-ψ (min (g x) (g y))
      rcases lt_or_gt_of_ne ag with a|a
      · have pos := mul_pos (sub_pos.mpr a) (sub_pos.mpr sg)
        rw [area,if_pos pos,val,max_eq_right a.le,min_eq_left a.le]; ring
      · have neg := mul_neg_of_neg_of_pos (sub_neg.mpr a) (sub_pos.mpr sg)
        rw [area,if_neg (not_lt_of_ge neg.le),val,max_eq_left a.le,min_eq_right a.le]; ring
  · have lo : ¬BankSide t l f c := fun b => eq (on.mpr ⟨b.1,b.2.1⟩)
    have hi : ¬BankSide t l (-f) (-c) := fun b => eq (on.mpr ⟨neg_injective b.1,neg_injective b.2.1⟩)
    rw [if_neg eq,if_neg hi,if_neg lo,sub_zero]

private theorem sum_subtype_if {α : Type*} [Fintype α] (P : α→Prop)
    [Fintype (Subtype P)] (w : α→ℝ) :
    (∑ i : Subtype P,w i.val)=∑ i,if P i then w i else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩)
    (fun i _ j _ eq => Subtype.ext eq)
    (fun x hx => ⟨⟨x,(Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

private theorem line_charge {n : ℕ} (d : RealDissection n) (θ c : ℝ) (ψ : ℝ→ℝ) (E : Point→Point→ℝ)
    (value : ∀ i l,lineNormal θ (fromEnd (d.pieces i) l)=c → lineNormal θ (toEnd (d.pieces i) l)=c →
      E (fromEnd (d.pieces i) l) (toEnd (d.pieces i) l)=
        ψ (dot (ray θ) (toEnd (d.pieces i) l))-ψ (dot (ray θ) (fromEnd (d.pieces i) l))) :
    (∑ s : Fin d.count×Label,if sideCarrier (d.pieces s.1) s.2={v | lineNormal θ v=c} then
      edgeCharge E (d.pieces s.1) s.2 else 0)=
    bankPotential d (neg_ne_zero.mpr (lineNormal_ne θ)) (polarChart θ c).opposite ψ-
      bankPotential d (lineNormal_ne θ) (polarChart θ c) ψ := by
  classical
  have expand {f : Point →ₗ[ℝ] ℝ} {g : ℝ} (nf : f≠0) (G : CutChart f g) (axis : G.axis=dot (ray θ)) :
      bankPotential d nf G ψ = ∑ s : Fin d.count×Label,
        if BankSide (d.pieces s.1) s.2 f g then spanValue θ ψ (d.pieces s.1) s.2 else 0 := by
    letI : Fintype (EdgeIndex d f g) := Fintype.ofFinite _
    unfold bankPotential
    simpa only [EdgeIndex.hi,EdgeIndex.lo,EdgeIndex.left,EdgeIndex.right,axis,spanValue] using
      sum_subtype_if (fun s : Fin d.count×Label => BankSide (d.pieces s.1) s.2 f g)
        (fun s => spanValue θ ψ (d.pieces s.1) s.2)
  rw [expand _ _ rfl,expand _ _ rfl,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun s _ => charge_on_line θ c ψ E _ (EdgeIndex.nd d s.1) s.2 (value s.1 s.2))

/-- A line-additive edge quantity has the same oriented boundary sum on
any two triangle dissections of the polygon. Its potential can differ
between supporting lines. -/
theorem dissection_current_eq {n : ℕ} (d e : RealDissection n) (E : Point→Point→ℝ)
    (pot : ∀ θ c : ℝ, ∃ ψ : ℝ→ℝ, ∀ a b : Point, a≠b → lineNormal θ a=c → lineNormal θ b=c →
      E a b=ψ (dot (ray θ) b)-ψ (dot (ray θ) a)) :
    (∑ i,current E (d.pieces i))=∑ i,current E (e.pieces i) := by
  classical
  let lines (d : RealDissection n) := Finset.univ.image
    (fun s : Fin d.count×Label => sideCarrier (d.pieces s.1) s.2)
  let Λ := lines d ∪ lines e
  let charge (d : RealDissection n) (L : Set Point) := ∑ s : Fin d.count×Label,
    if sideCarrier (d.pieces s.1) s.2=L then edgeCharge E (d.pieces s.1) s.2 else 0
  have collect (d : RealDissection n) (sub : lines d⊆Λ) :
      (∑ L∈Λ,charge d L)=∑ i,current E (d.pieces i) := by
    unfold charge; rw [Finset.sum_comm]
    have mem (s : Fin d.count×Label) : sideCarrier (d.pieces s.1) s.2∈Λ :=
      sub (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',mem,if_true,Fintype.sum_prod_type,sum_edges]
  rw [← collect d Finset.subset_union_left,← collect e Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro L hl
  have chart (d : RealDissection n) (hl : L∈lines d) : ∃ θ c : ℝ,L={v | lineNormal θ v=c} := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hl
    exact has_chart _ _ (Leaves.ne (EdgeIndex.nd d s.1)
      (show Leaves (d.pieces s.1) s.2 _ _ from Or.inl ⟨rfl,rfl⟩))
  obtain ⟨θ,c,rfl⟩ := (Finset.mem_union.mp hl).elim (chart d) (chart e)
  obtain ⟨ψ,hψ⟩ := pot θ c
  have expands (d : RealDissection n) := line_charge d θ c ψ E (fun i l =>
    hψ _ _ (Leaves.ne (EdgeIndex.nd d i) (show Leaves (d.pieces i) l _ _ from Or.inl ⟨rfl,rfl⟩)))
  rw [show charge d _=_ from expands d,show charge e _=_ from expands e]
  linarith only [signed_bank_potential d e (lineNormal_ne θ) (polarChart θ c) ψ]

end RegularPolygonTiling.CornerWinding
