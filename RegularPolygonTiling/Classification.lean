module

public import RegularPolygonTiling.Geometry
public import RegularPolygonTiling.Obstructions
public import RegularPolygonTiling.AngleSearch

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

/-! The geometric classification from angle data, boundary counts and sector constructions. -/

private theorem of_rational_canonical (k : Key) (h : CanonicalQ k) :
    Canonical k.sides k.angles := by
  rcases h with h|h
  · left
    have hm := h.map (fun x : ℚ => (x : ℝ))
    simpa [Key.angles,central] using hm
  · right
    have hm := h.map (fun x : ℚ => (x : ℝ))
    simpa [Key.angles,halfCentral] using hm

/-- The congruent boundary and area identity supplies annihilation by the
    real-cyclotomic coefficient rows. In the exceptional decagon, the chosen
    polygon side touches a tile with its 18-degree corner, forcing v+w>0. -/
def BoundaryAreaReduction : Prop :=
  ∀ r ∈ records, ∀ s, r.key.angles.Perm s → Realizes r.key.sides s →
    ∃ u v w : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 < u+v+w ∧
      (r.key = decagonKey → 0 < v+w) ∧ (∀ row ∈ r.rows, row.eval u v w = 0)

private theorem sector_sine_pos (n : ℕ) (hn : AllowedOrder n) :
    0 < Real.sin (2 * Real.pi / (n : ℝ)) := by
  have h₂ : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n from hn.1)
  have h₀ : (0 : ℝ) < (n : ℝ) := by linarith
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ h₀).mpr
  calc
    2 * Real.pi = Real.pi * 2 := mul_comm _ _
    _ < Real.pi * (n : ℝ) := mul_lt_mul_of_pos_left h₂ Real.pi_pos

private theorem sectorPrototype_nondegenerate (n : ℕ) (hn : AllowedOrder n) :
    (sectorPrototype n).nondegenerate := by
  simp [Triangle.nondegenerate, sectorPrototype, (sector_sine_pos n hn).ne']

private theorem halfSectorPrototype_nondegenerate (n : ℕ) (hn : AllowedOrder n) :
    (halfSectorPrototype n).nondegenerate := by
  simp [Triangle.nondegenerate, halfSectorPrototype, (sector_sine_pos n hn).ne']

private theorem realize_sectors (build : SectorConstructions) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) (hs : Canonical n s) : Realizes n s := by
  obtain ⟨shape, tiles, hshape, htiles⟩ := build n hn
  rcases hs with hs | hs
  · exact ⟨_, sectorPrototype_nondegenerate n hn, shape.trans hs.symm, tiles⟩
  · exact ⟨_, halfSectorPrototype_nondegenerate n hn, hshape.trans hs.symm, htiles⟩

theorem classification (geom : GeometricAngleReduction)
    (area : BoundaryAreaReduction) (build : SectorConstructions) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  constructor
  · intro ht
    by_contra hc
    obtain ⟨k, hkn, hf, hp, hcond, htip⟩ := geom n s hn ht hc
    have hkc : ¬ Canonical k.sides k.angles := by
      rw [hkn]
      intro h
      rcases h with h | h
      · exact hc (Or.inl (hp.symm.trans h))
      · exact hc (Or.inr (hp.symm.trans h))
    have hnpos : 0 < k.sides := by
      have := hn.1
      omega
    obtain ⟨r, hr, hkey⟩ := enumeration_complete k hnpos
      (by simpa only [hkn] using hf) hcond (fun h => hkc (of_rational_canonical k h)) htip
    have hp' : r.key.angles.Perm s := by simpa only [hkey] using hp
    have ht' : Realizes r.key.sides s := by simpa [hkey,hkn] using ht
    obtain ⟨u,v,w,hu,hv,hw,hne,hlong,hrows⟩ := area r hr s hp' ht'
    exact all_obstructed r hr u v w hu hv hw hne hlong hrows
  · exact realize_sectors build n s hn

end RegularPolygonTiling
