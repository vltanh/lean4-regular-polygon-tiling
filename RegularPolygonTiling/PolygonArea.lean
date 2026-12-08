module

public import RegularPolygonTiling.TilingArea
public import RegularPolygonTiling.SectorFan

@[expose] public section

noncomputable section
namespace RegularPolygonTiling
open MeasureTheory
open scoped ENNReal

private theorem positive_sector_sine (n : ℕ) (hn : 3 ≤ n) : 0 < Real.sin (2*Real.pi/(n:ℝ)) := by
  have hn' : 2 < (n:ℝ) := by exact_mod_cast (show 2 < n by omega)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ (by linarith : (0:ℝ)<n)).mpr
  nlinarith [mul_pos (sub_pos.mpr hn') Real.pi_pos]

/-- Lebesgue area of the actual convex hull of the unit-circle vertices. -/
theorem polygon_area (n : ℕ) (hn : 3 ≤ n) :
    MeasureTheory.volume (polygon n) = ENNReal.ofReal ((n:ℝ)*Real.sin (2*Real.pi/(n:ℝ))/2) := by
  obtain ⟨hcon,hd,hu⟩ := sectorFan_tiles n hn
  rw [← hu, triangle_union_volume _ hd]
  have hsector : |(sectorPrototype n).cross| = Real.sin (2*Real.pi/(n:ℝ)) := by
    simp [Triangle.cross,sectorPrototype,abs_of_pos (positive_sector_sine n hn)]
  have hpiece (i : Fin n) : volume (sectorTile n i).region = ENNReal.ofReal (Real.sin (2*Real.pi/(n:ℝ))/2) := by
    rw [Triangle.region_volume,abs_cross_of_congruent (hcon i),hsector]
  simp only [hpiece,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (n:ℝ)*Real.sin (2*Real.pi/(n:ℝ))/2 = (n:ℝ)*(Real.sin (2*Real.pi/(n:ℝ))/2) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- For any actual tiling with the normalized angles of a candidate, the
multiplicity times the twice-area of one tile equals twice the polygon area.
The common sine scale is computed from the prototype. -/
theorem tiles_sine_area (k : Key) (hn : 3 ≤ k.sides) (t : Triangle) (ht : t.nondegenerate)
    (hperm : t.angles.Perm k.angles) (h : Tiles k.sides t) :
    ∃ m : ℕ, 0 < m ∧
      (m:ℝ)*t.sineScale^2 * Real.sin (Real.pi*(k.a:ℝ)/(k.denominator:ℝ)) *
        Real.sin (Real.pi*(k.b:ℝ)/(k.denominator:ℝ)) * Real.sin (Real.pi*(k.c:ℝ)/(k.denominator:ℝ)) =
        (k.sides:ℝ)*Real.sin (2*Real.pi/(k.sides:ℝ)) := by
  obtain ⟨m,hm,harea⟩ := tiles_volume k.sides t h
  have hs := (t.sineScale_spec ht).2.2.2.2
  rw [sineProduct_perm t k hperm] at hs
  rw [polygon_area k.sides hn] at harea
  have hsine := positive_sector_sine k.sides hn
  have hreal := congrArg ENNReal.toReal harea
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
  refine ⟨m,hm,?_⟩
  linear_combination (m:ℝ)*hs - 2*hreal

end RegularPolygonTiling
