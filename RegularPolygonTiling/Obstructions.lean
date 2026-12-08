module

public import RegularPolygonTiling.Data

@[expose] public section

namespace RegularPolygonTiling

private theorem blockPositive (r : Record) (c : Relation) (ok : r.valid = true)
    (hc : c ∈ r.relations) (hp : positive c.target) : Blocks r := by
  intro u v w hu hv hw hne _ hrows
  have he := relation_vanishes r ok c hc u v w hrows
  exact (ne_of_gt (positive_eval c.target hp u v w hu hv hw hne)) he

private theorem casePentagon30 : Blocks (records[0]!) := by
  intro u v w hu hv hw hne _ hrows
  have e₁ := relation_vanishes _ (by decide : (records[0]!).valid = true)
    ((records[0]!).relations[0]!) (by decide) u v w hrows
  have e₂ := relation_vanishes _ (by decide : (records[0]!).valid = true)
    ((records[0]!).relations[1]!) (by decide) u v w hrows
  change (⟨0,0,0,1,0,1⟩ : Row).eval u v w = 0 at e₁
  change (⟨19,-38,0,46,0,27⟩ : Row).eval u v w = 0 at e₂
  simp only [Row.eval] at e₁ e₂
  ring_nf at e₁ e₂
  have hv' : v = 0 := by
    have : v^2 = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    simpa using this
  have hw' : w = 0 := by
    have : w^2 = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    simpa using this
  subst v; subst w
  have hh : u^2 = 0 := by nlinarith
  have : u = 0 := by simpa using hh
  omega

private theorem casePentagon20 : Blocks (records[1]!) := by
  intro u v w hu hv hw hne _ hrows
  have e₁ := relation_vanishes _ (by decide : (records[1]!).valid = true)
    ((records[1]!).relations[0]!) (by decide) u v w hrows
  have e₂ := relation_vanishes _ (by decide : (records[1]!).valid = true)
    ((records[1]!).relations[1]!) (by decide) u v w hrows
  change (⟨0,0,0,1,0,1⟩ : Row).eval u v w = 0 at e₁
  change (⟨-19,0,19,-8,0,11⟩ : Row).eval u v w = 0 at e₂
  simp only [Row.eval] at e₁ e₂
  ring_nf at e₁ e₂
  have hv' : v = 0 := by
    have : v^2 = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    simpa using this
  have hw' : w = 0 := by
    have : w^2 = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    simpa using this
  subst v; subst w
  have hh : u^2 = 0 := by nlinarith
  have : u = 0 := by simpa using hh
  omega

private theorem casePentagon10 : Blocks (records[2]!) := by
  intro u v w hu hv hw hne _ hrows
  have e₁ := relation_vanishes _ (by decide : (records[2]!).valid = true)
    ((records[2]!).relations[0]!) (by decide) u v w hrows
  have e₂ := relation_vanishes _ (by decide : (records[2]!).valid = true)
    ((records[2]!).relations[1]!) (by decide) u v w hrows
  have e₃ := relation_vanishes _ (by decide : (records[2]!).valid = true)
    ((records[2]!).relations[2]!) (by decide) u v w hrows
  change (⟨0,0,1,0,0,0⟩ : Row).eval u v w = 0 at e₁
  change (⟨0,0,0,0,1,0⟩ : Row).eval u v w = 0 at e₂
  change (⟨-1,1,0,4,0,5⟩ : Row).eval u v w = 0 at e₃
  simp only [Row.eval] at e₁ e₂ e₃
  ring_nf at e₁ e₂ e₃
  have hw' : w = 0 := by
    by_contra hn
    have hz₁ : u*w = 0 := by nlinarith
    have hz₂ : v*w = 0 := by nlinarith
    have hu' := (mul_eq_zero.mp hz₁).resolve_right hn
    have hv' := (mul_eq_zero.mp hz₂).resolve_right hn
    subst u; subst v
    have hh : w^2 = 0 := by nlinarith
    exact hn (by simpa using hh)
  subst w
  have hs : (u-v)^2 = 5*v^2 := by nlinarith
  have hv' := denominator_zero hs
  subst v
  have hh : u^2 = 0 := by nlinarith
  have : u = 0 := by simpa using hh
  omega

private theorem caseDecagon : Blocks (records[4]!) := by
  intro u v w hu hv hw _ hlong hrows
  have h := hlong (by decide)
  have e := relation_vanishes _ (by decide : (records[4]!).valid = true)
    ((records[4]!).relations[0]!) (by decide) u v w hrows
  change (⟨0,0,1,1,0,3⟩ : Row).eval u v w = 0 at e
  simp only [Row.eval] at e
  ring_nf at e
  have hv' : v = 0 := by
    have : v^2 = 0 := by nlinarith [mul_nonneg hu hw, sq_nonneg w, sq_nonneg v]
    simpa using this
  have hw' : w = 0 := by
    have : w^2 = 0 := by nlinarith [mul_nonneg hu hw, sq_nonneg w, sq_nonneg v]
    simpa using this
  omega

private macro "positive_case" i:num : tactic =>
  `(tactic| exact blockPositive (records[$i]!) ((records[$i]!).relations[0]!)
    (by decide) (by decide) (by
      unfold positive
      decide))

theorem all_obstructed (r : Record) (hr : r ∈ records) : Blocks r := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  · exact casePentagon30
  · exact casePentagon20
  · exact casePentagon10
  · positive_case 3
  · exact caseDecagon
  · positive_case 5
  · positive_case 6
  · positive_case 7
  · positive_case 8
  · positive_case 9
  · positive_case 10
  · positive_case 11
  · positive_case 12
  · positive_case 13
  · positive_case 14
  · positive_case 15
  · positive_case 16

end RegularPolygonTiling
