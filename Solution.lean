module

public import RegularPolygonTiling.Interface

@[expose] public section

namespace RegularPolygonTiling

/-- Over all 21 exceptional polygon orders, the angle and vertex-count
conditions force a standard shape, the isosceles tip, or a listed triple. -/
theorem angleAlternatives (k : Key) (hn : k.sides ∈ finiteOrders) (h : AngleConditions k) :
    CanonicalQ k ∨ TipShape k ∨ k ∈ exceptionalKeys := by
  classical
  by_cases hc : CanonicalQ k
  · exact Or.inl hc
  by_cases ht : TipShape k
  · exact Or.inr (Or.inl ht)
  have posOrders : finiteOrders.all (fun n => decide (0 < n)) = true := by decide
  have hnpos : 0 < k.sides := of_decide_eq_true (List.all_eq_true.mp posOrders _ hn)
  obtain ⟨r, hr, hkey⟩ := enumeration_complete k hnpos hn h hc ht
  refine Or.inr (Or.inr ?_)
  rw [keys_from_records]
  exact List.mem_map.mpr ⟨r, hr, hkey⟩

/-- The displayed catalogue has seventeen distinct normalized keys. -/
theorem catalogueSize : exceptionalKeys.Nodup ∧ exceptionalKeys.length = 17 := by
  decide

/-- All seventeen displayed quadratic systems exclude a positive-length
boundary with nonnegative integer counts, including the decagon side condition. -/
theorem noBoundaryCounts (k : Key) (rows : List Row) (hk : (k, rows) ∈ boundarySystems)
    (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hnz : 0 < u+v+w)
    (hdec : k = decagonKey → 0 < v+w) :
    ¬ (∀ r ∈ rows, r.eval u v w = 0) := by
  rw [systems_from_records] at hk
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hk
  have he₁ : r.key = k := congrArg Prod.fst he
  have he₂ : r.rows = rows := congrArg Prod.snd he
  subst k
  subst rows
  exact all_obstructed r hr u v w hu hv hw hnz hdec

/-- The Euclidean classification, conditional on the geometric reduction
for actual tilings, the boundary-area equations, and the two sector constructions. -/
theorem conditionalClassification (angleReduction : GeometricAngleReduction)
    (boundaryReduction : GeometricBoundaryEquations) (sectors : SectorConstructions)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  refine classification angleReduction ?_ sectors n s hn
  intro r hr
  apply boundaryReduction r.key r.rows
  rw [systems_from_records]
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

end RegularPolygonTiling
