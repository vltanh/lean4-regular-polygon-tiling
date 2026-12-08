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


private theorem canonical_of_cap_free_alternatives (k : Key) (d : LabelledDissection k)
    (hn : AllowedOrder k.sides) (alts : CanonicalQ k ∨ TipShape k ∨
      k∈records.map Record.key ∨ k∈extraAreaKeys) : Canonical k.sides k.angles := by
  have realized : Realizes k.sides k.angles := ⟨d.prototype,d.nd,by simpa only [d.angles] using List.Perm.refl k.angles,
    d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  rcases alts with canon|tip|old|extra
  · exact of_rational_canonical k canon
  · have hp : k.angles.Perm (tipAngles k.sides) := by
      simpa [Key.angles,tipAngles] using tip.map (fun x : ℚ => (x : ℝ))
    obtain ⟨t,ht,perm,tiles⟩ := realized
    exact (tipShapeImpossible k.sides hn ⟨t,ht,perm.trans hp,tiles⟩).elim
  · exact (exceptional_impossible k (by rwa [keys_from_records]) realized).elim
  · exact (extra_area_impossible k extra realized).elim

/-- At the 21 finite orders, an irregular normalized dissection has canonical
angles. The hypotheses concern only this dissection and its key. -/
theorem finite_labelled_irregular_canonical (k : Key) (d : LabelledDissection k)
    (hn : AllowedOrder k.sides) (finite : k.sides∈finiteOrders)
    (key : 0<k.a ∧ k.a≤k.b ∧ k.b≤k.c ∧ k.a+k.b+k.c=k.denominator ∧
      pack k.sides k.qa k.qb k.qc=k) (irr : d.irregular) : Canonical k.sides k.angles := by
  exact canonical_of_cap_free_alternatives k d hn (CapFree.alternatives k d hn finite key irr)

/-- At every finite order in the reduction, an actual irregular dissection,
with its labels in increasing angle order, has one of the two canonical shapes. -/
theorem finite_irregular_classification {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (finite : n∈finiteOrders) (ab : d.prototype.A≤d.prototype.B)
    (bc : d.prototype.B≤d.prototype.C) (irr : d.irregular) : Canonical n d.prototype.angles := by
  obtain ⟨k,D,kn,angles,key,hi⟩ := key_of_sorted_irregular d hn ab bc irr
    (irregular_incidence_rank n hn d irr)
  subst n
  rw [← angles]
  exact finite_labelled_irregular_canonical k D hn finite key hi

/-- For the finite orders the regular tiling law is the sole remaining
geometric input for the unrestricted realization equivalence. -/
theorem classification_of_finite_order (regular : RegularTilingAngleLaw)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) (finite : n∈finiteOrders) :
    Realizes n s ↔ Canonical n s := by
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  obtain ⟨d,perm,ab,bc⟩ := sorted_dissection ht
  have canon : Canonical n d.prototype.angles := by
    by_cases irr : d.irregular
    · exact finite_irregular_classification d hn finite ab bc irr
    · exact regular n hn d irr
  rcases canon with h|h
  · exact Or.inl (perm.symm.trans h)
  · exact Or.inr (perm.symm.trans h)

/-- For arbitrary allowed orders the remaining inputs are the regular metric
alternative and the rational large-order theorem. At the finite orders all
corner multiplicities are allowed in the incidence calculation. -/
theorem classification_of_metric_and_large_order (metric : RegularMetricLaw)
    (large : LargeOrderAngleLaw) (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) :
    Realizes n s ↔ Canonical n s := by
  have regular := regular_classification_of_metric metric
  by_cases finite : n∈finiteOrders
  · exact classification_of_finite_order regular n s hn finite
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  by_contra nc
  obtain ⟨k,d,kn,perm,_,_⟩ :=
    irregular_rational_reduction regular irregular_incidence_rank n s hn ht nc
  subst n
  have bound : 25≤k.sides ∧ k.sides≠30 ∧ k.sides≠42 := by
    obtain ⟨_,_,_,_⟩ := hn
    simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at finite
    omega
  rcases large k bound.1 bound.2.1 bound.2.2 d with (h|h)|tip
  · exact nc (Or.inl (perm.symm.trans h))
  · exact nc (Or.inr (perm.symm.trans h))
  · obtain ⟨t,nd,shape,tiles⟩ := ht
    exact tipShapeImpossible k.sides hn ⟨t,nd,(shape.trans perm.symm).trans tip,tiles⟩

/-- The regular tiling proof only needs the marked-side routes and ordered
local fans when one of the paired sides is extremal. The other input is the
rational large-order angle theorem. -/
theorem classification_of_routing_and_large_order (routes : ExtremalRoutingLaw)
    (large : LargeOrderAngleLaw) (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) :
    Realizes n s ↔ Canonical n s := by
  exact classification_of_metric_and_large_order (regular_metric_of_extremal_routing routes) large n s hn

/-- At any given order a true result of the finite test suffices for the full
classification under the regular metric alternative. -/
theorem classification_of_order_test (metric : RegularMetricLaw) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) (checked : CapFree.orderTest n=true) : Realizes n s ↔ Canonical n s := by
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  by_contra nc
  obtain ⟨k,d,kn,perm,key,irr⟩ :=
    irregular_rational_reduction (regular_classification_of_metric metric)
      irregular_incidence_rank n s hn ht nc
  subst n
  rcases CapFree.alternatives_of_order_test k d hn checked key irr with c|t|o|e|large
  · rcases of_rational_canonical k c with h|h
    · exact nc (Or.inl (perm.symm.trans h))
    · exact nc (Or.inr (perm.symm.trans h))
  · obtain ⟨T,nd,shape,tiles⟩ := ht
    have hp : k.angles.Perm (tipAngles k.sides) := by
      simpa [Key.angles,tipAngles] using t.map (fun x : ℚ => (x : ℝ))
    exact tipShapeImpossible k.sides hn ⟨T,nd,(shape.trans perm.symm).trans hp,tiles⟩
  · obtain ⟨T,nd,shape,tiles⟩ := ht
    exact exceptional_impossible k (by rwa [keys_from_records]) ⟨T,nd,shape.trans perm.symm,tiles⟩
  · obtain ⟨T,nd,shape,tiles⟩ := ht
    exact extra_area_impossible k e ⟨T,nd,shape.trans perm.symm,tiles⟩
  · obtain ⟨T,nd,shape,tiles⟩ := ht
    exact large_area_impossible k large ⟨T,nd,shape.trans perm.symm,tiles⟩


/-- The full finite gap in the 2012 theorem, for actual irregular dissections
whose vertex labels are arranged in increasing order of the three angles. -/
theorem irregular_classification_to_420 {n : ℕ} (d : RealDissection n) (hn : AllowedOrder n)
    (upper : n≤420) (ab : d.prototype.A≤d.prototype.B) (bc : d.prototype.B≤d.prototype.C)
    (irr : d.irregular) : Canonical n d.prototype.angles := by
  obtain ⟨k,D,kn,angles,key,hi⟩ :=
    key_of_sorted_irregular d hn ab bc irr (irregular_incidence_rank n hn d irr)
  subst n
  rw [← angles]
  have result := CapFree.alternatives_of_order_test k D hn
    (CapFree.order_test_to_420 k.sides hn upper) key hi
  rcases result with c|t|o|e|l
  · exact of_rational_canonical k c
  · exact canonical_of_cap_free_alternatives k D hn (Or.inr (Or.inl t))
  · exact canonical_of_cap_free_alternatives k D hn (Or.inr (Or.inr (Or.inl o)))
  · exact canonical_of_cap_free_alternatives k D hn (Or.inr (Or.inr (Or.inr e)))
  · have h : Realizes k.sides k.angles := ⟨D.prototype,D.nd,
      by simpa only [D.angles] using List.Perm.refl k.angles,
      D.count,D.positive,D.pieces,D.congruent,D.disjoint,D.covers⟩
    exact (large_area_impossible k l h).elim

/-- The original 2012 theorem already covers n>420. Its remaining cases
reduce to the regular tiling law up to 420 and a finite arithmetic check. -/
theorem classification_with_2012_large_orders
    (regular : ∀ n, AllowedOrder n → n≤420 → ∀ d : RealDissection n,
      ¬ d.irregular → Canonical n d.prototype.angles)
    (published : ∀ n, 420<n → ∀ s, Realizes n s → Canonical n s)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  by_cases small : n≤420
  · obtain ⟨d,perm,ab,bc⟩ := sorted_dissection ht
    have h : Canonical n d.prototype.angles := by
      by_cases irr : d.irregular
      · exact irregular_classification_to_420 d hn small ab bc irr
      · exact regular n hn small d irr
    rcases h with h|h
    · exact Or.inl (perm.symm.trans h)
    · exact Or.inr (perm.symm.trans h)
  · exact published n (by omega) s ht

/-- Classification of all the previously unsettled orders, directly from the
existence of a tiling by congruent triangles. -/
theorem classification_to_420 (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) (upper : n≤420) :
    Realizes n s ↔ Canonical n s := by
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  obtain ⟨d,perm,ab,bc⟩ := sorted_dissection ht
  have c : Canonical n d.prototype.angles := by
    by_cases irr : d.irregular
    · exact irregular_classification_to_420 d hn upper ab bc irr
    · exact regular_tiling_angle_law n hn d irr
  exact c.elim (fun h => Or.inl (perm.symm.trans h)) (fun h => Or.inr (perm.symm.trans h))

/-- Laczkovich's 2012 result above 420 completes the classification once the
finite range has been handled. Its precise statement is an explicit premise. -/
theorem classification_from_2012_tail
    (published : ∀ n, 420<n → ∀ s, Realizes n s → Canonical n s)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  by_cases small : n≤420
  · exact classification_to_420 n s hn small
  · exact ⟨published n (by omega) s,canonicalRealizes n hn.1 s⟩

/-- It suffices to find one original vertex occupied by at most two tile
angles in each normalized irregular dissection of a large polygon. -/
theorem classification_from_one_large_corner
    (corner : ∀ (k : Key) (d : LabelledDissection k), 421≤k.sides →
      (0<k.a ∧ k.a≤k.b ∧ k.b≤k.c ∧ k.a+k.b+k.c=k.denominator) → d.irregular →
      ∃ x∈polygonCorners k.sides, (vertexCounts d.pieces x).p+(vertexCounts d.pieces x).q+
        (vertexCounts d.pieces x).r≤2)
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  by_cases small : n≤420
  · exact classification_to_420 n s hn small
  refine ⟨?_,canonicalRealizes n hn.1 s⟩
  intro ht
  obtain ⟨d,perm,ab,bc⟩ := sorted_dissection ht
  have h : Canonical n d.prototype.angles := by
    by_cases irr : d.irregular
    · obtain ⟨k,D,kn,angles,key,I⟩ := key_of_sorted_irregular d hn ab bc irr
        (irregular_incidence_rank n hn d irr)
      subst n
      rw [← angles]
      have valid : CapFree.keydata k := ⟨key.1,key.2.1,key.2.2.1,key.2.2.2.1⟩
      have big : 421≤k.sides := by omega
      exact of_rational_canonical k (large_canonical_of_one_corner k D big valid I (corner k D big valid I))
    · exact regular_tiling_angle_law n hn d irr
  exact h.elim (fun h => Or.inl (perm.symm.trans h)) (fun h => Or.inr (perm.symm.trans h))

/-- The same classification follows from conjugate angle identities at
one original vertex in each large irregular dissection. -/
theorem classification_from_one_large_galois_corner
    (corner : ∀ (k : Key) (d : LabelledDissection k), 421≤k.sides →
      (0<k.a ∧ k.a≤k.b ∧ k.b≤k.c ∧ k.a+k.b+k.c=k.denominator) → d.irregular →
      ∃ x∈polygonCorners k.sides, GaloisCorner k (vertexCounts d.pieces x))
    (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  apply classification_from_one_large_corner _ n s hn
  intro k d big key irr
  obtain ⟨x,hx,gal⟩ := corner k d big key irr
  exact ⟨x,hx,CornerArithmetic.cap_above_420 k _ big key.1 (key.1.trans_le key.2.1)
    ((key.1.trans_le key.2.1).trans_le key.2.2.1) key.2.2.2 gal⟩

/-- A regular polygon other than the triangle, square or regular hexagon
admits exactly the centre-fan and half-fan congruent triangular tile shapes.
Arbitrary finite dissections and all relabellings are included. -/
theorem regular_polygon_classification (n : ℕ) (s : List ℝ) (hn : AllowedOrder n) :
    Realizes n s ↔ Canonical n s := by
  apply classification_from_one_large_galois_corner _ n s hn
  intro k d big key _
  have hn' : 3≤k.sides := by omega
  exact ⟨Fan.vertex k.sides 0,Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,rfl⟩,
    ConjugateTiling.first_corner_galois k d hn' key⟩

end RegularPolygonTiling
