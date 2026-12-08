module

public import RegularPolygonTiling.Geometry
public import RegularPolygonTiling.Obstructions
public import RegularPolygonTiling.AngleSearch

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

/-! Explicit interfaces to the parts of the paper still to be ported to
Lean. These hypotheses keep the theorem below conditional. -/

/-- Published regular/irregular and large-order reductions, corner theorem,
    conjugacy condition and elementary angle counting. -/
def GeometricAngleReduction : Prop :=
  ∀ n s, AllowedOrder n → Realizes n s → ¬ Canonical n s →
    ∃ k : Key, k.sides = n ∧ n ∈ finiteOrders ∧ k.angles.Perm s ∧
      AngleConditions k ∧ ¬ TipShape k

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

/-- Realization via the center sectors and their bisected halves. -/
def SectorConstructions : Prop :=
  ∀ n s, AllowedOrder n → Canonical n s → Realizes n s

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
  · exact build n s hn

end RegularPolygonTiling
