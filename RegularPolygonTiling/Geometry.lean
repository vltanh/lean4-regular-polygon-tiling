module

public import Mathlib
public import RegularPolygonTiling.Certificate

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

abbrev Point := ℝ × ℝ

def squaredDistance (p q : Point) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

structure Triangle where
  p : Point
  q : Point
  r : Point

def Triangle.nondegenerate (t : Triangle) : Prop :=
  (t.q.1-t.p.1)*(t.r.2-t.p.2) ≠ (t.q.2-t.p.2)*(t.r.1-t.p.1)

def Triangle.region (t : Triangle) : Set Point := convexHull ℝ {t.p, t.q, t.r}

/-- Labelled SSS congruence allows both orientations. Vertices may be
    relabelled when choosing each triangle in a tiling. -/
def Triangle.congruent (s t : Triangle) : Prop :=
  squaredDistance s.q s.r = squaredDistance t.q t.r ∧
  squaredDistance s.r s.p = squaredDistance t.r t.p ∧
  squaredDistance s.p s.q = squaredDistance t.p t.q

def angleAt (origin a b : Point) : ℝ :=
  Real.arccos (((a.1-origin.1)*(b.1-origin.1) + (a.2-origin.2)*(b.2-origin.2)) /
    (Real.sqrt (squaredDistance origin a) * Real.sqrt (squaredDistance origin b))) /
    Real.pi

def Triangle.angles (t : Triangle) : List ℝ :=
  [angleAt t.p t.q t.r, angleAt t.q t.r t.p, angleAt t.r t.p t.q]

def polygon (n : ℕ) : Set Point := convexHull ℝ (Set.range (fun i : Fin n =>
  let arg := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  (Real.cos arg, Real.sin arg)))

/-- A congruent dissection of the regular n-gon using exactly m labelled triangles. -/
def TilesWithCount (n m : ℕ) (prototype : Triangle) : Prop :=
  ∃ pieces : Fin m → Triangle, (∀ i, (pieces i).congruent prototype) ∧
    (∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)) ∧
    (⋃ i, (pieces i).region) = polygon n

def Tiles (n : ℕ) (prototype : Triangle) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (pieces : Fin m → Triangle),
    (∀ i, (pieces i).congruent prototype) ∧
    (∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)) ∧
    (⋃ i, (pieces i).region) = polygon n

def Realizes (n : ℕ) (angles : List ℝ) : Prop :=
  ∃ t : Triangle, t.nondegenerate ∧ t.angles.Perm angles ∧ Tiles n t

def AllowedOrder (n : ℕ) : Prop := 3 ≤ n ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6

def central (n : ℕ) : List ℝ :=
  let h := 1/2 - 1/(n : ℝ)
  [h, h, 2/(n : ℝ)]

def halfCentral (n : ℕ) : List ℝ :=
  [1/2 - 1/(n : ℝ), 1/(n : ℝ), 1/2]

def Canonical (n : ℕ) (s : List ℝ) : Prop := s.Perm (central n) ∨ s.Perm (halfCentral n)

def Key.angles (k : Key) : List ℝ := k.rationals.map (fun q : ℚ => (q : ℝ))

/-- The two shapes in the classification are distinct. The half-sector
    has a right angle, whereas every central angle is strictly smaller. -/
theorem shapes_distinct (n : ℕ) (hn : AllowedOrder n) :
    ¬ (central n).Perm (halfCentral n) := by
  rcases hn with ⟨h, h₃, h₄, _⟩
  have hn5 : 5 ≤ n := by omega
  have hnR : (4 : ℝ) < (n : ℝ) := by exact_mod_cast (show 4 < n by omega)
  have hp : 0 < (n : ℝ) := by linarith
  have hi : 0 < 1/(n : ℝ) := by positivity
  have h₂ : 2/(n : ℝ) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  intro he
  have hm : (1/2 : ℝ) ∈ central n := he.mem_iff.mpr (by simp [halfCentral])
  simp only [central, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm|hm|hm <;> linarith

/-- The sector cut out by the origin and the first two polygon vertices. -/
def sectorPrototype (n : ℕ) : Triangle :=
  let θ := 2 * Real.pi / (n : ℝ)
  ⟨(0, 0), (1, 0), (Real.cos θ, Real.sin θ)⟩

/-- One half of the first sector, with its third vertex at the side midpoint. -/
def halfSectorPrototype (n : ℕ) : Triangle :=
  let θ := 2 * Real.pi / (n : ℝ)
  ⟨(0, 0), (1, 0), ((1 + Real.cos θ) / 2, Real.sin θ / 2)⟩

private theorem sector_sine_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
  have h₂ : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
  have h₀ : (0 : ℝ) < (n : ℝ) := by linarith
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ h₀).mpr
  calc
    2 * Real.pi = Real.pi * 2 := mul_comm _ _
    _ < Real.pi * (n : ℝ) := mul_lt_mul_of_pos_left h₂ Real.pi_pos

theorem sectorPrototype_nondegenerate (n : ℕ) (hn : 3 ≤ n) :
    (sectorPrototype n).nondegenerate := by
  simp [Triangle.nondegenerate, sectorPrototype, (sector_sine_pos n hn).ne']

theorem halfSectorPrototype_nondegenerate (n : ℕ) (hn : 3 ≤ n) :
    (halfSectorPrototype n).nondegenerate := by
  simp [Triangle.nondegenerate, halfSectorPrototype, (sector_sine_pos n hn).ne']

end RegularPolygonTiling
