module

public import Mathlib

@[expose] public section

namespace RegularPolygonTiling

/-- Angles are sorted, given in units of π. -/
structure Key where
  sides : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  denominator : ℕ
  deriving DecidableEq, Repr, Inhabited

def Key.rationals (k : Key) : List ℚ :=
  [(k.a : ℚ)/k.denominator, (k.b : ℚ)/k.denominator, (k.c : ℚ)/k.denominator]

/-- Coefficients in the order u², 2uv, 2uw, v², 2vw, w². -/
structure Row where
  aa : ℤ
  ab : ℤ
  ac : ℤ
  bb : ℤ
  bc : ℤ
  cc : ℤ
  deriving DecidableEq, Repr, Inhabited

def Row.eval (r : Row) (u v w : ℤ) : ℤ :=
  r.aa*u^2 + r.ab*(2*u*v) + r.ac*(2*u*w) +
  r.bb*v^2 + r.bc*(2*v*w) + r.cc*w^2

def Row.scale (r : Row) (k : ℤ) : Row :=
  ⟨k*r.aa, k*r.ab, k*r.ac, k*r.bb, k*r.bc, k*r.cc⟩

def Row.add (r s : Row) : Row :=
  ⟨r.aa+s.aa, r.ab+s.ab, r.ac+s.ac, r.bb+s.bb, r.bc+s.bc, r.cc+s.cc⟩

def combine : List ℤ → List Row → Row
  | k :: ks, r :: rs => (r.scale k).add (combine ks rs)
  | _, _ => ⟨0,0,0,0,0,0⟩

theorem combine_vanishes (ks : List ℤ) (rs : List Row) (u v w : ℤ)
    (h : ∀ r ∈ rs, r.eval u v w = 0) : (combine ks rs).eval u v w = 0 := by
  induction ks generalizing rs with
  | nil => simp [combine, Row.eval]
  | cons k ks ih =>
    cases rs with
    | nil => simp [combine, Row.eval]
    | cons r rs =>
      have h₁ := h r (by simp)
      have h₂ := ih rs (by intro s hs; exact h s (List.mem_cons_of_mem _ hs))
      calc
        (combine (k::ks) (r::rs)).eval u v w =
            k * r.eval u v w + (combine ks rs).eval u v w := by
              simp only [combine, Row.add, Row.scale, Row.eval]; ring
        _ = 0 := by rw [h₁, h₂]; ring

structure Relation where
  weights : List ℤ
  multiplier : ℤ
  target : Row
  deriving DecidableEq, Inhabited

def Relation.valid (rows : List Row) (c : Relation) : Bool :=
  decide (c.weights.length = rows.length ∧ c.multiplier ≠ 0 ∧
    combine c.weights rows = c.target.scale c.multiplier)

structure Record where
  key : Key
  rows : List Row
  relations : List Relation
  deriving Inhabited

def Record.valid (r : Record) : Bool := r.relations.all (Relation.valid r.rows)

theorem relation_vanishes (r : Record) (ok : r.valid = true)
    (c : Relation) (hc : c ∈ r.relations) (u v w : ℤ)
    (h : ∀ s ∈ r.rows, s.eval u v w = 0) : c.target.eval u v w = 0 := by
  have hvalid : Relation.valid r.rows c = true :=
    (List.all_eq_true.mp ok) _ hc
  change decide (_ ∧ _ ∧ _) = true at hvalid
  obtain ⟨_, hn, hs⟩ := of_decide_eq_true hvalid
  have hz := combine_vanishes c.weights r.rows u v w h
  rw [hs] at hz
  have hmul : c.multiplier * c.target.eval u v w = 0 := by
    convert hz using 1 <;> simp only [Row.eval, Row.scale] <;> ring
  exact (mul_eq_zero.mp hmul).resolve_left hn

def positive (r : Row) : Prop :=
  0 < r.aa ∧ 0 < r.ab ∧ 0 < r.ac ∧ 0 < r.bb ∧ 0 < r.bc ∧ 0 < r.cc

theorem positive_eval (r : Row) (hr : positive r) (u v w : ℤ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hne : 0 < u+v+w) :
    0 < r.eval u v w := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hr
  unfold Row.eval
  by_cases hp : 0 < u
  · positivity
  by_cases hp' : 0 < v
  · positivity
  have hp'' : 0 < w := by omega
  positivity

/-- No nonzero rational has square 5. -/
theorem denominator_zero {a b : ℤ} (h : a^2 = 5*b^2) : b = 0 := by
  by_contra hb
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hq : (a : ℚ)^2 = 5*(b : ℚ)^2 := by exact_mod_cast h
  have hs : IsSquare (5 : ℚ) := by
    refine ⟨(a : ℚ) / b, ?_⟩
    field_simp [hbq] <;> nlinarith [hq]
  have hp : Nat.Prime 5 := by decide
  exact hp.not_isSquare (Rat.isSquare_natCast_iff.mp hs)

def decagonKey : Key := ⟨10,1,2,7,10⟩

/-- At least one boundary side can be chosen to contain a longer edge
    in the exceptional decagon. All other records allow any side. -/
def Blocks (r : Record) : Prop :=
  ∀ u v w : ℤ, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 < u+v+w →
    (r.key = decagonKey → 0 < v+w) →
    (∀ s ∈ r.rows, s.eval u v w = 0) → False

end RegularPolygonTiling
