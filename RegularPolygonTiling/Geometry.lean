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
