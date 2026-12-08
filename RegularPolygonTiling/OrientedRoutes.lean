module

public import RegularPolygonTiling.MarkedRays

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting.CutIntervals
open Label Set

variable {ι κ : Type*}

def StartPair (I : CutIntervals ι) (J : CutIntervals κ) (left : ι→Label) (right : κ→Label) (s : ℝ) : Prop :=
  ∃ i j,I.lo i=s ∧ J.lo j=s ∧ left i=A ∧ right j≠A

def BankStart (I : CutIntervals ι) (J : CutIntervals κ) (left : ι→Label) (right : κ→Label) (s : ℝ) : Prop :=
  StartPair I J left right s ∨ StartPair I.flip J.flip left right (-s)

def BankRun (I : CutIntervals ι) (J : CutIntervals κ) (left : ι→Label) (s z : ℝ) : Prop :=
  RunEnd I J left s z ∨ RunEnd I.flip J.flip left (-s) (-z)

def BankSwitch (I : CutIntervals ι) (J : CutIntervals κ) (left : ι→Label) (z : ℝ) : Prop :=
  (∃ j,J.lo j < z ∧ z < J.hi j) ∧
    ((∃ i,I.hi i=z ∧ left i=A) ∧ (∃ i,I.lo i=z ∧ left i≠A) ∨
     (∃ i,I.lo i=z ∧ left i=A) ∧ (∃ i,I.hi i=z ∧ left i≠A))

theorem endpoint_flip (I : CutIntervals ι) (x : ℝ) : I.flip.IsEndpoint (-x) ↔ I.IsEndpoint x := by
  simp only [IsEndpoint,flip,neg_inj,or_comm]

theorem BankStart.endpoints {I : CutIntervals ι} {J : CutIntervals κ} {l : ι→Label} {r : κ→Label} {s : ℝ}
    (has : BankStart I J l r s) : I.IsEndpoint s ∧ J.IsEndpoint s := by
  rcases has with ⟨i,j,si,sj,_⟩|⟨i,j,si,sj,_⟩
  · exact ⟨⟨i,Or.inl si⟩,⟨j,Or.inl sj⟩⟩
  · exact ⟨⟨i,Or.inr (neg_injective si)⟩,⟨j,Or.inr (neg_injective sj)⟩⟩

theorem BankRun.switch {I : CutIntervals ι} {J : CutIntervals κ} {l : ι→Label} {s z : ℝ}
    (has : BankRun I J l s z) : BankSwitch I J l z := by
  rcases has with h|h
  · exact ⟨h.across,Or.inl ⟨h.before,h.after⟩⟩
  · obtain ⟨j,lo,hi⟩ := h.across
    obtain ⟨i,b,yes⟩ := h.before; obtain ⟨k,a,no⟩ := h.after
    exact ⟨⟨j,neg_lt_neg_iff.mp hi,neg_lt_neg_iff.mp lo⟩,
      Or.inr ⟨⟨i,neg_injective b,yes⟩,⟨k,neg_injective a,no⟩⟩⟩

theorem BankSwitch.endpoints {I : CutIntervals ι} {J : CutIntervals κ} {l : ι→Label} {z : ℝ}
    (h : BankSwitch I J l z) : I.IsEndpoint z ∧ ¬J.IsEndpoint z := by
  obtain ⟨⟨j,lo,hi⟩,t⟩ := h
  refine ⟨?_,no_end_in_open J lo hi⟩
  rcases t with ⟨⟨i,e,_⟩,_⟩|⟨⟨i,e,_⟩,_⟩
  · exact ⟨i,Or.inr e⟩
  · exact ⟨i,Or.inl e⟩

theorem BankRun.unique {I : CutIntervals ι} {J : CutIntervals κ} {l : ι→Label} {s t z : ℝ}
    (a : BankRun I J l s z) (b : BankRun I J l t z) (se : I.IsEndpoint s ∧ J.IsEndpoint s)
    (te : I.IsEndpoint t ∧ J.IsEndpoint t) : s=t := by
  rcases a with a|a <;> rcases b with b|b
  · exact a.source_unique b se te
  · exact (a.no_reverse b).elim
  · exact (b.no_reverse a).elim
  · exact neg_injective (a.source_unique b ⟨(endpoint_flip I _).2 se.1,(endpoint_flip J _).2 se.2⟩
      ⟨(endpoint_flip I _).2 te.1,(endpoint_flip J _).2 te.2⟩)

theorem support_flip (I : CutIntervals ι) (x : ℝ) : -x∈I.flip.support ↔ x∈I.support := by
  simp only [support,mem_iUnion,mem_Icc,flip,neg_le_neg_iff,and_comm]

theorem BankStart.route [Fintype ι] [Fintype κ] {I : CutIntervals ι} {J : CutIntervals κ}
    {l : ι→Label} {r : κ→Label} {s : ℝ} (start : BankStart I J l r s) (same : I.support=J.support)
    (a b c : ℝ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (ext : ¬InSideCone a b c)
    (li : ∀ i,I.hi i-I.lo i=lengthOf a b c (l i)) (lj : ∀ j,J.hi j-J.lo j=lengthOf a b c (r j)) :
    ∃ z,BankRun I J l s z := by
  have build {I : CutIntervals ι} {J : CutIntervals κ} {s : ℝ} (str : StartPair I J l r s)
      (eq : I.support=J.support) (p : ∀ i,I.hi i-I.lo i=lengthOf a b c (l i))
      (q : ∀ j,J.hi j-J.lo j=lengthOf a b c (r j)) : ∃ z,RunEnd I J l s z := by
    obtain ⟨i,j,si,sj,y,n⟩ := str
    obtain ⟨e,u,v,cu,cv⟩ := paired_chains I J eq i j (si.trans sj.symm)
    obtain ⟨z,h⟩ := run_end_of_chains I J l r a b c ap bp cp ext p q i j u v e cu cv (si.trans sj.symm) y n
    exact ⟨z,si ▸ h⟩
  rcases start with f|rev
  · obtain ⟨z,h⟩ := build f same li lj
    exact ⟨z,Or.inl h⟩
  · have supp : I.flip.support=J.flip.support := by
      ext x
      have hI := support_flip I (-x); have hJ := support_flip J (-x)
      rw [same] at hI
      simpa only [neg_neg] using hI.trans hJ.symm
    have rii (i) : I.flip.hi i-I.flip.lo i=lengthOf a b c (l i) := by
      change -I.lo i- -I.hi i=_; rw [← li]; ring
    have rjj (j) : J.flip.hi j-J.flip.lo j=lengthOf a b c (r j) := by
      change -J.lo j- -J.hi j=_; rw [← lj]; ring
    obtain ⟨z,h⟩ := build rev supp rii rjj
    exact ⟨-z,Or.inr (by simpa using h)⟩

end RegularPolygonTiling.MismatchRouting.CutIntervals
