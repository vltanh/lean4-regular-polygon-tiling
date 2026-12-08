module

public import RegularPolygonTiling.PassingLine

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.MismatchRouting
open Label

/-- Interchange the two labels of equal multiplicity when the other paired
side is the extremal one. -/
def tagOf (swap : Bool) (l : Label) : Label :=
  if swap then match l with | A => B | B => A | C => C else l

/-- The actual side with the specified opposite-vertex label, taken in either
orientation with its first endpoint at x. -/
def Leaves (t : Triangle) (l : Label) (x y : Point) : Prop :=
  (fromEnd t l=x ∧ toEnd t l=y) ∨ (fromEnd t l=y ∧ toEnd t l=x)

/-- Two tile sides start along the same ray at x and exactly one is marked. -/
def SharedMismatch {n : ℕ} (d : RealDissection n) (swap : Bool) (x : Point) : Prop :=
  ∃ i j : Fin d.count, ∃ l k : Label, ∃ y z : Point, ∃ r : ℝ,
    tagOf swap l=A ∧ tagOf swap k≠A ∧ Leaves (d.pieces i) l x y ∧ Leaves (d.pieces j) k x z ∧
    0 < r ∧ z-x=r • (y-x)

/-- Marked and unmarked sides start in opposite directions along the
support of the tile passing through x. -/
def SideSwitch {n : ℕ} (d : RealDissection n) (swap : Bool) (x : Point) : Prop :=
  (passingTiles d x).Nonempty ∧
    ∃ i j : Fin d.count, ∃ l k : Label, ∃ y z : Point, ∃ r : ℝ,
      tagOf swap l=A ∧ tagOf swap k≠A ∧ Leaves (d.pieces i) l x y ∧ Leaves (d.pieces j) k x z ∧
      0 < r ∧ z-x=(-r) • (y-x)

end RegularPolygonTiling.MismatchRouting
