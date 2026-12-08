module

public import RegularPolygonTiling.PassingTiles

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Label

namespace CutIntervals
variable {ι κ : Type*}

def IsEndpoint (I : CutIntervals ι) (x : ℝ) : Prop := ∃ i, I.lo i=x ∨ I.hi i=x

theorem no_end_in_open (I : CutIntervals ι) {x : ℝ} {i : ι}
    (lo : I.lo i < x) (hi : x < I.hi i) : ¬ I.IsEndpoint x := by
  rintro ⟨j,eq⟩
  by_cases same : j=i
  · subst j; rcases eq with h|h <;> linarith
  · have pj := I.positive j
    rcases I.ordered j i same with ch|ch <;> rcases eq with h|h <;> linarith

/-- Every endpoint strictly inside a chain is an actual cut of the chain. -/
private theorem endpoint_prefix {I : CutIntervals ι} {s t : ℝ} {list : List ι}
    (ch : I.Chain s t list) {x : ℝ} (lower : s < x) (upper : x ≤ t) (atE : I.IsEndpoint x) :
    ∃ p q, list=p++q ∧ x=s+(p.map fun i => I.hi i-I.lo i).sum := by
  induction ch with
  | nil z => linarith
  | @cons i t tail step ih =>
    rcases lt_trichotomy x (I.hi i) with below|equal|above
    · exact (no_end_in_open I lower below atE).elim
    · exact ⟨[i],tail,rfl,by simp; linarith⟩
    · obtain ⟨p,q,split,eq⟩ := ih above upper
      refine ⟨i::p,q,by rw [List.cons_append,← split],?_⟩
      simp only [List.map_cons,List.sum_cons]; linarith

private theorem after_prefix {I : CutIntervals ι} {s t : ℝ} {list : List ι}
    (ch : I.Chain s t list) {p q : List ι} {i : ι} (split : list=p++i::q) :
    I.lo i=s+(p.map fun k => I.hi k-I.lo k).sum := by
  induction ch generalizing p with
  | nil z => simp at split
  | @cons j endPt tail ch ih =>
    cases p with
    | nil => simp only [List.nil_append,List.cons.injEq] at split; simp [← split.1]
    | cons a p =>
      simp only [List.cons_append,List.cons.injEq] at split
      have next := ih split.2
      rw [← split.1]; simp only [List.map_cons,List.sum_cons]; linarith

private theorem map_split {α β : Type*} (f : α→β) (w : List α) (p q : List β) (h : β)
    (eq : w.map f=p++h::q) : ∃ a i b,w=a++i::b ∧ a.map f=p ∧ f i=h ∧ b.map f=q := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => simp at eq
    | cons i b => simp only [List.map_cons,List.nil_append,List.cons.injEq] at eq; exact ⟨[],i,b,rfl,rfl,eq⟩
  | cons k p ih =>
    cases w with
    | nil => simp at eq
    | cons i t =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at eq
      obtain ⟨a,j,b,cut,am,jm,bm⟩ := ih t eq.2
      exact ⟨i::a,j,b,by rw [List.cons_append,← cut],by simp [eq.1,am],jm,bm⟩

private theorem chain_mass {I : CutIntervals ι} (tag : ι→Label) (a b c : ℝ)
    (lens : ∀ i,I.hi i-I.lo i=lengthOf a b c (tag i)) (w : List ι) :
    (w.map fun i => I.hi i-I.lo i).sum=wordLength a b c (w.map tag) := by
  simp [wordLength,List.map_map,lens,Function.comp_def]

/-- In the part of a chain preceding its first unmarked interval, all bank
endpoints are at integral positive multiples of the marked length. -/
private theorem marked_prefix {I : CutIntervals ι} (tag : ι→Label) (a : ℝ)
    (lens : ∀ i,tag i=A → I.hi i-I.lo i=a) {s t : ℝ} {w : List ι} (ch : I.Chain s t w)
    (p rest : List ι) (eq : w=p++rest) (marks : ∀ i∈p,tag i=A) (x : ℝ) (lo : s < x)
    (bound : x ≤ s+(p.length:ℝ)*a) (endpoint : I.IsEndpoint x) :
    ∃ j : ℕ,0 < j ∧ j ≤ p.length ∧ x=s+(j:ℝ)*a := by
  induction p generalizing s w with
  | nil => simp at bound; linarith
  | cons i p ih =>
    subst w
    cases ch with
    | cons step =>
      have len := lens i (marks i (List.mem_cons_self ..))
      rcases lt_trichotomy x (I.hi i) with less|same|more
      · exact (no_end_in_open I lo less endpoint).elim
      · exact ⟨1,by decide,by simp,by push_cast; linarith⟩
      · have short : x ≤ I.hi i+(p.length:ℝ)*a := by
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at bound; linarith only [bound,len]
        obtain ⟨j,jp,jl,eq⟩ := ih step rfl (fun y hy => marks y (List.mem_cons_of_mem _ hy)) more short
        exact ⟨j+1,by omega,by simpa using Nat.succ_le_succ jl,by push_cast; linarith only [eq,len]⟩

/-- The local data at the first marked-to-unmarked transition. The open
interval from the source to the terminal contains no endpoint common to
the two banks; this is what makes the source recoverable from the terminal. -/
structure RunEnd (I : CutIntervals ι) (J : CutIntervals κ) (tag : ι→Label) (start finish : ℝ) : Prop where
  advance : start < finish
  before : ∃ i,I.hi i=finish ∧ tag i=A
  after : ∃ i,I.lo i=finish ∧ tag i≠A
  across : ∃ j,J.lo j < finish ∧ finish < J.hi j
  noShared : ∀ x,start < x → x < finish → ¬(I.IsEndpoint x ∧ J.IsEndpoint x)

/-- Recover the physical endpoints of the marked run from the two lists of
indexed intervals, and rule out every intervening simultaneous endpoint. -/
theorem run_end_of_chains (I : CutIntervals ι) (J : CutIntervals κ)
    (tag : ι→Label) (other : κ→Label) (a b c : ℝ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (extreme : ¬InSideCone a b c) (lens : ∀ i,I.hi i-I.lo i=lengthOf a b c (tag i))
    (leno : ∀ i,J.hi i-J.lo i=lengthOf a b c (other i))
    (i : ι) (j : κ) (u : List ι) (v : List κ) (t : ℝ)
    (cu : I.Chain (I.lo i) t (i::u)) (cv : J.Chain (J.lo j) t (j::v))
    (start : I.lo i=J.lo j) (mark : tag i=A) (mixed : other j≠A) :
    ∃ z, RunEnd I J tag (I.lo i) z := by
  have mass : wordLength a b c ((i::u).map tag)=wordLength a b c ((j::v).map other) := by
    rw [← chain_mass tag a b c lens,← chain_mass other a b c leno,cu.length,cv.length,start]
  simp only [List.map_cons,mark] at mass
  obtain ⟨k,l,rest,p,q,vv,kp,unmarked,eq,div,lo,hi,avoid⟩ :=
    route_words a b c ap bp cp extreme (u.map tag) (v.map other) (other j) mixed mass
  have cut : (i::u).map tag=List.replicate k A++l::rest := by simpa [mark] using eq
  obtain ⟨pp,ii,tail,up,pm,im,tm⟩ := map_split tag (i::u) _ _ _ cut
  have plen : pp.length=k := by simpa using congrArg List.length pm
  have ma : ∀ e∈pp,tag e=A := by
    intro e he
    have h : tag e∈pp.map tag := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [pm] at h; simpa using (List.eq_of_mem_replicate h)
  let z := I.lo i+(k:ℝ)*a
  obtain ⟨qq,jj,rt,down,qm,jm,_⟩ := map_split other (j::v) p q vv div
  have jl := after_prefix cv down
  rw [chain_mass other a b c leno,qm,← start] at jl
  have inside : J.lo jj < z ∧ z < J.hi jj := by
    have ln := leno jj
    rw [jm] at ln
    dsimp [z]; constructor <;> linarith
  have il := after_prefix cu up
  rw [chain_mass tag a b c lens,pm] at il
  have runlen : wordLength a b c (List.replicate k A)=(k:ℝ)*a := by
    simp [wordLength,List.map_replicate,lengthOf,nsmul_eq_mul]
  rw [runlen] at il
  have pred : ∃ e,I.hi e=z ∧ tag e=A := by
    cases pre : pp.reverse with
    | nil =>
      have l0 : pp=[] := by simpa using congrArg List.reverse pre
      simp [l0] at plen
      omega
    | cons e tail' =>
      have ep : pp=tail'.reverse++[e] := by simpa using congrArg List.reverse pre
      have idx : i::u=tail'.reverse++e::ii::tail := by simpa [ep,List.append_assoc] using up
      have l := after_prefix cu idx
      have len := lens e
      have label := ma e (by simp [ep])
      rw [label] at len
      change I.hi e-I.lo e=a at len
      have step : wordLength a b c (pp.map tag)=wordLength a b c (tail'.reverse.map tag)+a := by
        simp [ep,wordLength,label,lengthOf]
      rw [pm,runlen] at step
      rw [chain_mass tag a b c lens] at l
      exact ⟨e,by dsimp [z]; linarith only [step,len,l],label⟩
  refine ⟨z,⟨by dsimp [z]; linarith [mul_pos (show (0:ℝ) < k by exact_mod_cast kp) ap],
    pred,⟨ii,il,by rwa [im]⟩,⟨jj,inside⟩,?_⟩⟩
  intro x lx xz pair
  have bnd : x ≤ I.lo i+(pp.length:ℝ)*a := by rw [plen]; exact xz.le
  obtain ⟨h,hp,hk,hx⟩ := marked_prefix tag a (fun e he => by simpa [he,lengthOf] using lens e)
    cu pp (ii::tail) up ma x lx bnd pair.1
  have endT := cu.le
  have zz : z ≤ t := by
    have aux {r s : ℝ} {items : List ι} (cc : I.Chain r s items) :
        ∀ e∈items,I.lo e ≤ s := by
      induction cc with
      | nil => simp
      | @cons e b tl step ih =>
        intro v hv
        rcases List.mem_cons.mp hv with h|h
        · subst v; exact (I.positive e).le.trans step.le
        · exact ih v h
    rw [← show I.lo ii=z from il]
    exact aux cu ii (by rw [up]; simp)
  obtain ⟨initial,rest',split,eqx⟩ := endpoint_prefix cv (start ▸ lx) (xz.le.trans zz) pair.2
  rw [chain_mass other a b c leno,← start] at eqx
  have cutBelow : other j::v.map other=initial.map other++rest'.map other := by simpa using congrArg (List.map other) split
  exact avoid h hp (plen ▸ hk) _ _ cutBelow (by linarith only [hx,eqx])

/-- A terminal cannot arise from two different sources on the same oriented
line: the nearer source would be an intermediate common endpoint. -/
theorem RunEnd.source_unique {I : CutIntervals ι} {J : CutIntervals κ} {tag : ι→Label}
    {s t z : ℝ} (a : RunEnd I J tag s z) (b : RunEnd I J tag t z)
    (se : I.IsEndpoint s ∧ J.IsEndpoint s) (te : I.IsEndpoint t ∧ J.IsEndpoint t) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (a.noShared t h b.advance te).elim
  · exact h
  · exact (b.noShared s h a.advance se).elim

def flip (I : CutIntervals ι) : CutIntervals ι where
  lo i := -I.hi i
  hi i := -I.lo i
  positive i := neg_lt_neg (I.positive i)
  ordered i j ne := (I.ordered j i ne.symm).imp neg_le_neg neg_le_neg

/-- Reversing the direction cannot create a second incoming route at the
same terminal. The tile ending there would have to be marked and unmarked. -/
theorem RunEnd.no_reverse {I : CutIntervals ι} {J : CutIntervals κ} {tag : ι→Label}
    {s t z : ℝ} (a : RunEnd I J tag s z) : ¬RunEnd I.flip J.flip tag t (-z) := by
  intro rev
  obtain ⟨i,iz,yes⟩ := a.before
  obtain ⟨j,jz,no⟩ := rev.after
  change -I.hi j = -z at jz
  have same : i=j := by
    by_contra diff
    have e := neg_injective jz
    have p := I.positive i; have q := I.positive j
    rcases I.ordered i j diff with lt|lt <;> linarith
  exact no (same ▸ yes)

/-- The bank containing the passing tile at a terminal is uniquely
determined as well. -/
theorem RunEnd.no_other_bank {I : CutIntervals ι} {J : CutIntervals κ} {tag : ι→Label} {other : κ→Label}
    {s t z : ℝ} (a : RunEnd I J tag s z) : ¬ RunEnd J I other t z := by
  intro b
  obtain ⟨j,lo,hi⟩ := a.across
  obtain ⟨k,ek,_⟩ := b.before
  exact no_end_in_open J lo hi ⟨k,Or.inr ek⟩

end CutIntervals

/-- A marked/unmarked simultaneous start on an actual dissection gives a
strictly later terminal with a unique passing bank, a change in side type,
and no intervening simultaneous endpoint. -/
theorem real_run_end {n : ℕ} (d : RealDissection n) (f : Point →ₗ[ℝ] ℝ) (nf : f≠0)
    (c : ℝ) (F : CutChart f c) (i : EdgeIndex d f c) (j : EdgeIndex d (-f) (-c))
    (above : ∃ w∈polygon n,c < f w) (below : ∃ w∈polygon n,f w < c)
    (start : (EdgeIndex.intervals F nf).lo i=(EdgeIndex.intervals F.opposite (neg_ne_zero.mpr nf)).lo j)
    (yes : i.val.2=A) (no : j.val.2≠A)
    (extreme : ¬InSideCone (sideLength d.prototype.q d.prototype.r) (sideLength d.prototype.r d.prototype.p)
      (sideLength d.prototype.p d.prototype.q)) :
    ∃ z,CutIntervals.RunEnd (EdgeIndex.intervals F nf)
      (EdgeIndex.intervals (d:=d) F.opposite (neg_ne_zero.mpr nf))
      (fun k : EdgeIndex d f c => k.val.2) ((EdgeIndex.intervals F nf).lo i) z := by
  obtain ⟨t,u,v,cu,cv,_⟩ := geometric_words d f nf c F i j above below start
  obtain ⟨ap,bp,cp,_⟩ := SideRatio.triangle_metric d.prototype d.nd
  exact CutIntervals.run_end_of_chains _ _ _ _ _ _ _ ap bp cp extreme
    (EdgeIndex.interval_length F nf) (EdgeIndex.interval_length F.opposite (neg_ne_zero.mpr nf))
    i j u v t cu cv start yes no

end RegularPolygonTiling.MismatchRouting
