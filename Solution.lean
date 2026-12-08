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

/-- None of the seventeen exceptional angle triples can satisfy the real
boundary-length and tile-area equation with nonnegative integer counts of
positive total, subject to the stated longer-side condition at the decagon. -/
theorem noTrigonometricCounts (k : Key) (hk : k ∈ exceptionalKeys)
    (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hnz : 0 < u+v+w)
    (hdec : k = decagonKey → 0 < v+w) : ¬ Area.TrigonometricIdentity k u v w := by
  rw [keys_from_records] at hk
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hk
  subst k
  intro h
  exact all_obstructed r hr u v w hu hv hw hnz hdec
    (Area.rows_of_identity r hr u v w (Area.cyclotomic_of_trigonometric r hr u v w h))

/-- The two proposed similarity classes are distinct at every allowed order. -/
theorem sectorShapesDistinct (n : ℕ) (hn : AllowedOrder n) :
    ¬ (central n).Perm (halfCentral n) := by
  exact shapes_distinct n hn

/-- Each of the sixteen listed angle triples other than the distinguished
decagon triple is impossible in an actual Euclidean dissection. -/
theorem exceptional_impossible_except_decagon (k : Key) (hk : k ∈ exceptionalKeys)
    (hne : k ≠ decagonKey) : ¬ Realizes k.sides k.angles := by
  intro h
  obtain ⟨t,ht,hperm,hT⟩ := h
  have horders : exceptionalKeys.all (fun a => decide (3 ≤ a.sides)) = true := by decide
  have hn : 3 ≤ k.sides := of_decide_eq_true (List.all_eq_true.mp horders k hk)
  obtain ⟨u,v,w,hu,hv,hw,hpos,chord⟩ := firstSide_counts k hn t ht hperm hT
  obtain ⟨m,hm,area⟩ := tiles_sine_area k hn t ht hperm hT
  have hdata : Area.SideAndAreaData k u v w :=
    ⟨m,t.sineScale,hm,(t.sineScale_spec ht).1,chord,area⟩
  exact noTrigonometricCounts k hk u v w hu hv hw hpos (fun h => (hne h).elim)
    (Area.trigonometric_of_side_area k u v w hdata)

/-- Before applying the local boundary obstruction, the only remaining
noncanonical possibility is the explicitly identified decagon angle triple. -/
theorem classification_up_to_decagon (angleReduction : GeometricAngleReduction)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) (ht : Realizes n s) :
    Canonical n s ∨ (n = 10 ∧ decagonKey.angles.Perm s) := by
  classical
  by_cases h : Canonical n s
  · exact Or.inl h
  obtain ⟨r,hr,hs,hp⟩ := record_of_noncanonical angleReduction n s hn ht h
  have hk : r.key ∈ exceptionalKeys := by
    rw [keys_from_records]; exact List.mem_map.mpr ⟨r,hr,rfl⟩
  by_cases hd : r.key = decagonKey
  · exact Or.inr ⟨by simpa only [hd,decagonKey] using hs.symm,by simpa only [hd] using hp⟩
  · obtain ⟨t,ht',hts,hT⟩ := ht
    exact (exceptional_impossible_except_decagon r.key hk hd
      ⟨t,ht',hts.trans hp.symm,by simpa [hs] using hT⟩).elim

/-- Every one of the seventeen normalized exceptional shapes is impossible
for an actual congruent dissection, including the distinguished decagon. -/
theorem exceptional_impossible (k : Key) (hk : k ∈ exceptionalKeys) :
    ¬ Realizes k.sides k.angles := by
  classical
  by_cases h : k = decagonKey
  · subst k
    rintro ⟨t,ht,perm,tiles⟩
    obtain ⟨u,v,w,hu,hv,hw,hlong,hchord⟩ := decagon_long_counts decagonMarkedSide t ht perm tiles
    obtain ⟨m,hm,harea⟩ := tiles_sine_area decagonKey (by decide) t ht perm tiles
    have hdata : Area.SideAndAreaData decagonKey u v w :=
      ⟨m,t.sineScale,hm,(t.sineScale_spec ht).1,hchord,harea⟩
    exact noTrigonometricCounts decagonKey hk u v w hu hv hw (by omega) (fun _ => hlong)
      (Area.trigonometric_of_side_area decagonKey u v w hdata)
  · exact exceptional_impossible_except_decagon k hk h

/-- The classification of arbitrary congruent dissections assuming the
published global geometric angle reduction. -/
theorem conditionalClassification (angleReduction : GeometricAngleReduction)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  rcases classification_up_to_decagon angleReduction n s hn ht with h|⟨rfl,hp⟩
  · exact h
  obtain ⟨t,hti,hshape,hT⟩ := ht
  exact (exceptional_impossible decagonKey (by decide) ⟨t,hti,hshape.trans hp.symm,hT⟩).elim

/-- Classification under the published regular/irregular reduction, large-order
classification and polygon-corner conjugacy and multiplicity conditions. -/
theorem classification_of_published_angle_laws (rational : IrregularRationalReduction)
    (large : LargeOrderAngleLaw) (corners : CornerConjugacyLaw) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  apply conditionalClassification _ n s hn
  apply geometricAngleReduction_of_local_laws rational large
  intro k hk d ha hsum
  have orders : finiteOrders.all (fun i => decide (3 ≤ i)) = true := by decide
  have hk3 := of_decide_eq_true (List.all_eq_true.mp orders _ hk)
  obtain ⟨hc,ho⟩ := labelled_vertex_weights k d hk3
  refine ⟨?_,ho⟩
  intro x hx
  obtain ⟨pos,weight⟩ := hc x hx
  obtain ⟨cap,galois⟩ := corners k hk d ha hsum x hx
  exact ⟨pos,cap,weight,galois⟩

/-- The classification given the regular-tiling theorem, the large-order
theorem, and the polygon-corner conjugacy and multiplicity conditions. -/
theorem classification_of_geometric_laws (regular : RegularTilingAngleLaw)
    (large : LargeOrderAngleLaw) (corners : CornerConjugacyLaw) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  exact classification_of_published_angle_laws
    (irregular_rational_reduction regular irregular_incidence_rank) large corners n s hn

/-- The finite-order step only needs the geometric bound of two tile angles
per corner. The sign at each primitive conjugate follows from the area
of the congruent tiles and yields the needed arithmetic tests. -/
theorem classification_of_corner_cap (regular : RegularTilingAngleLaw)
    (large : LargeOrderAngleLaw) (cap : FiniteCornerCap) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s :=
  conditionalClassification (geometricAngleReduction_from_area
    (irregular_rational_reduction regular irregular_incidence_rank) large cap) n s hn

/-- Alternatively the published corner fractional-part equations suffice.
A prime descent and the 21 finite order checks give the corner cap. -/
theorem classification_of_corner_fractions (regular : RegularTilingAngleLaw)
    (large : LargeOrderAngleLaw) (corners : FiniteCornerFractions) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  apply classification_of_corner_cap regular large _ n s hn
  intro k finite d key x hx
  exact corner_cap_of_galois k _ finite key.1 (key.1.trans_le key.2.1)
    ((key.1.trans_le key.2.1).trans_le key.2.2.1) key.2.2.2 (corners k finite d key x hx)

/-- The classification of arbitrary geometric tilings given the regular
metric alternative, the large-order theorem, and the finite corner cap. -/
theorem classification_of_metric_and_corner_cap (metric : RegularMetricLaw)
    (large : LargeOrderAngleLaw) (cap : FiniteCornerCap) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  exact classification_of_corner_cap (regular_classification_of_metric metric) large cap n s hn

end RegularPolygonTiling
