module

public import RegularPolygonTiling.OppositeEdges

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Label

/-- Length of a word obtained by reading consecutive supported tile sides. -/
def lengthOf (a b c : ℝ) : Label → ℝ
  | A => a
  | B => b
  | C => c

def wordLength (a b c : ℝ) (w : List Label) : ℝ := (w.map (lengthOf a b c)).sum

private theorem cons_length (a b c : ℝ) (x : Label) (w : List Label) :
    wordLength a b c (x::w) = lengthOf a b c x+wordLength a b c w := by simp [wordLength]

private theorem append_length (a b c : ℝ) (v w : List Label) :
    wordLength a b c (v++w)=wordLength a b c v+wordLength a b c w := by simp [wordLength]

private theorem length_counts (a b c : ℝ) (w : List Label) :
    wordLength a b c w=(w.count A:ℝ)*a+(w.count B:ℝ)*b+(w.count C:ℝ)*c := by
  induction w with
  | nil => simp [wordLength]
  | cons h t ih =>
    cases h <;> simp [cons_length,lengthOf,List.count_cons,ih] <;> ring

private theorem a_length (a b c : ℝ) (k : ℕ) :
    wordLength a b c (List.replicate k A)=(k:ℝ)*a := by
  induction k with
  | zero => simp [wordLength]
  | succ k ih => rw [List.replicate_succ,cons_length,ih]; simp [lengthOf] <;> ring

private theorem run (w : List Label) :
    ∃ k v, w=List.replicate k A++v ∧ (v=[] ∨ ∃ h t, v=h::t ∧ h≠A) := by
  induction w with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons h t ih =>
    by_cases a : h=A
    · obtain ⟨k,v,eq,head⟩ := ih
      exact ⟨k+1,v,by rw [List.replicate_succ,eq,a]; rfl,head⟩
    · exact ⟨0,h::t,rfl,Or.inr ⟨h,t,rfl,a⟩⟩

private theorem positive_tail (a b c : ℝ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (w : List Label) : 0 ≤ wordLength a b c w := by
  rw [length_counts]; positivity

private theorem straddles (a b c : ℝ) (w : List Label) (s x : ℝ)
    (start : s < x) (finish : x < s+wordLength a b c w)
    (avoid : ∀ p q, w=p++q → x≠s+wordLength a b c p) :
    ∃ p h q, w=p++h::q ∧ s+wordLength a b c p < x ∧ x < s+wordLength a b c p+lengthOf a b c h := by
  induction w generalizing s with
  | nil => simp [wordLength] at finish; linarith
  | cons h t ih =>
    by_cases before : x < s+lengthOf a b c h
    · exact ⟨[],h,t,rfl,by simpa [wordLength] using start,by simpa [wordLength] using before⟩
    · have ne : x≠s+lengthOf a b c h := by simpa [wordLength] using avoid [h] t rfl
      have newStart : s+lengthOf a b c h < x := lt_of_le_of_ne (le_of_not_gt before) ne.symm
      have newFinish : x < s+lengthOf a b c h+wordLength a b c t := by rwa [cons_length,← add_assoc] at finish
      obtain ⟨p,l,q,eq,lo,hi⟩ := ih (s+lengthOf a b c h) newStart newFinish (fun p q eq => by
        have e := avoid (h::p) q (by rw [List.cons_append,← eq])
        simpa only [cons_length,add_assoc] using e)
      exact ⟨h::p,l,q,by rw [List.cons_append,← eq],by simpa only [cons_length,add_assoc] using lo,
        by simpa only [cons_length,add_assoc] using hi⟩

/-- At a mismatch on a straight internal segment, follow the initial run
of marked sides. It ends before the far end of the segment, just as the
marked side changes to an unmarked one. The end is strictly inside a
single opposing tile side. This constructs the route in one dimension. -/
theorem route_words (a b c : ℝ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (extreme : ¬ InSideCone a b c) (above below : List Label) (h : Label) (hm : h≠A)
    (len : wordLength a b c (A::above)=wordLength a b c (h::below)) :
    ∃ k l tail p q v, 0 < k ∧ l≠A ∧ A::above=List.replicate k A++l::tail ∧
      h::below=p++v::q ∧ wordLength a b c p < (k:ℝ)*a ∧
      (k:ℝ)*a < wordLength a b c p+lengthOf a b c v ∧
      (∀ j : ℕ, 0 < j → j ≤ k → ∀ u z, h::below=u++z → (j:ℝ)*a≠wordLength a b c u) := by
  have avoid (j : ℕ) (jp : 0 < j) (u z : List Label) (cut : h::below=u++z) :
      (j:ℝ)*a≠wordLength a b c u := by
    cases u with
    | nil => change (j:ℝ)*a≠0; exact (mul_pos (by exact_mod_cast jp) ap).ne'
    | cons hd t =>
      have same : h=hd := (List.cons.inj cut).1
      subst hd
      have pos : 0 < (h::t).count B+(h::t).count C := by
        cases h <;> simp_all [List.count_cons]
      rw [length_counts]
      exact no_common_end ap bp cp extreme j _ _ _ pos
  obtain ⟨m,rest,ini,he⟩ := run above
  let k := m+1
  have kp : 0 < k := Nat.succ_pos _
  have eq : A::above=List.replicate k A++rest := by rw [ini,List.replicate_succ]; rfl
  have formula : (k:ℝ)*a+wordLength a b c rest=wordLength a b c (h::below) := by
    rwa [eq,append_length,a_length] at len
  rcases he with empty|⟨l,tail,cons,unmarked⟩
  · rw [empty,show wordLength a b c []=0 by rfl,add_zero] at formula
    exact (avoid k kp (h::below) [] (List.append_nil _).symm formula).elim
  · have lp : 0 < lengthOf a b c l := by cases l <;> assumption
    rw [cons,cons_length] at formula
    have mpos : 0 < (k:ℝ)*a := mul_pos (by exact_mod_cast kp) ap
    have endGt : (k:ℝ)*a < 0+wordLength a b c (h::below) := by
      linarith [positive_tail a b c ap bp cp tail]
    obtain ⟨p,v,q,op,lo,hi⟩ := straddles a b c (h::below) 0 ((k:ℝ)*a) mpos endGt (by
      intro p q e; simpa using avoid k kp p q e)
    exact ⟨k,l,tail,p,q,v,kp,unmarked,by rwa [cons] at eq,op,by simpa using lo,
      by simpa using hi,fun j jp _ => avoid j jp⟩

end RegularPolygonTiling.MismatchRouting
