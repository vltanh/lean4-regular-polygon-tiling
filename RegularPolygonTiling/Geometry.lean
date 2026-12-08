module

public import RegularPolygonTiling.Defs

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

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

end RegularPolygonTiling
