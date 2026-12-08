module

public import RegularPolygonTiling.SectorAngles
public import RegularPolygonTiling.SectorFan
public import RegularPolygonTiling.Obstructions
public import RegularPolygonTiling.AngleSearch
public import RegularPolygonTiling.TipExclusion
public import RegularPolygonTiling.VertexIncidence

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

/-! Explicit interfaces to the parts of the paper still to be ported to
Lean. These hypotheses keep the theorem below conditional. -/

/-- Published regular/irregular and large-order reductions, corner theorem,
    conjugacy condition and elementary angle counting. -/
def GeometricAngleReduction : Prop :=
  ∀ n s, AllowedOrder n → Realizes n s → ¬ Canonical n s →
    s.Perm (tipAngles n) ∨
      ∃ k : Key, k.sides = n ∧ n ∈ finiteOrders ∧ k.angles.Perm s ∧ AngleConditions k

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

/-- Every canonical angle triple is realized by a congruent-triangle tiling
of the regular n-gon. The construction applies also for n = 3, 4, 6. -/
theorem canonicalRealizes (n : ℕ) (hn : 3 ≤ n) (s : List ℝ)
    (hs : Canonical n s) : Realizes n s := by
  obtain ⟨sh,hsh⟩ := sector_and_half_angles n hn
  obtain ⟨tiles,htiles⟩ := sectorAndHalfTile n hn
  rcases hs with hs | hs
  · exact ⟨_, sectorPrototype_nondegenerate n hn, sh.trans hs.symm, tiles⟩
  · exact ⟨_, halfSectorPrototype_nondegenerate n hn, hsh.trans hs.symm, htiles⟩

/-- The angle reduction and exhaustive arithmetic search attach one of the
seventeen concrete records to every noncanonical tiling. -/
theorem record_of_noncanonical (geom : GeometricAngleReduction) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) (ht : Realizes n s) (hc : ¬ Canonical n s) :
    ∃ r ∈ records, r.key.sides = n ∧ r.key.angles.Perm s := by
  rcases geom n s hn ht hc with tip | ⟨k, hkn, hf, hp, hcond⟩
  · obtain ⟨t,ht₀,hperm,hTiles⟩ := ht
    exact (tipShapeImpossible n hn ⟨t,ht₀,hperm.trans tip,hTiles⟩).elim
  · -- The tip is also removed when the finite-order alternative reports it.
    have htip : ¬ TipShape k := by
      intro tip
      have p := tip.map (fun x : ℚ => (x : ℝ))
      have cp : k.angles.Perm (tipAngles n) := by
        simpa [Key.angles, tipAngles, hkn] using p
      obtain ⟨t,ht₀,hperm,hTiles⟩ := ht
      exact tipShapeImpossible n hn ⟨t,ht₀,(hperm.trans hp.symm).trans cp,hTiles⟩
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
    exact ⟨r,hr,by simpa [hkey] using hkn,by simpa [hkey] using hp⟩

theorem classification (geom : GeometricAngleReduction)
    (area : BoundaryAreaReduction) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  constructor
  · intro ht
    by_contra hc
    obtain ⟨r,hr,hn',hp'⟩ := record_of_noncanonical geom n s hn ht hc
    have ht' : Realizes r.key.sides s := hn'.symm ▸ ht
    obtain ⟨u,v,w,hu,hv,hw,hne,hlong,hrows⟩ := area r hr s hp' ht'
    exact all_obstructed r hr u v w hu hv hw hne hlong hrows
  · exact canonicalRealizes n hn.1 s

end RegularPolygonTiling
