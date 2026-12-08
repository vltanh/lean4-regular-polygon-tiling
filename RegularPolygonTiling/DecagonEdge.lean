module

public import RegularPolygonTiling.FirstPolygonSide

@[expose] public section

noncomputable section
namespace RegularPolygonTiling

/-- In any putative tiling of the regular decagon by the (18°,36°,126°)
triangle, at least one actual tile has a segment on an actual polygon side
whose length exceeds the short side of the prototype. -/
def DecagonMarkedSide : Prop :=
  let v := fun j : ℕ =>
    let a := (j:ℝ)*(2*(Real.pi/((10:ℕ):ℝ)))
    (Real.cos a,Real.sin a)
  ∀ (t : Triangle), t.nondegenerate → t.angles.Perm decagonKey.angles →
    ∀ (m : ℕ) (pieces : Fin m → Triangle),
      (∀ i, (pieces i).congruent t) →
      (∀ i j, i ≠ j → Disjoint (interior (pieces i).region) (interior (pieces j).region)) →
      (⋃ i, (pieces i).region) = polygon 10 →
      ∃ (i : Fin 10) (j : Fin m) (x y : Point),
        (pieces j).region ∩ segment ℝ (v i.val) (v (i.val+1)) =
          segment ℝ x y ∧ t.sineScale * Real.sin (Real.pi/10) < sideLength x y

/-- The literal marked tile is retained in the side sum. It supplies a positive
count among the two longer side types on a chord of the regular decagon. -/
theorem decagon_long_counts (inc : DecagonMarkedSide) (t : Triangle) (ht : t.nondegenerate)
    (perm : t.angles.Perm decagonKey.angles) (tiles : Tiles 10 t) :
    ∃ u v w : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 < v+w ∧
      (t.sineScale * ((u:ℝ)*Real.sin (Real.pi*(decagonKey.a:ℝ)/(decagonKey.denominator:ℝ)) +
        (v:ℝ)*Real.sin (Real.pi*(decagonKey.b:ℝ)/(decagonKey.denominator:ℝ)) +
        (w:ℝ)*Real.sin (Real.pi*(decagonKey.c:ℝ)/(decagonKey.denominator:ℝ))))^2 =
        2*(1-Real.cos (2*Real.pi/(decagonKey.sides:ℝ))) := by
  obtain ⟨m,_,p,con,pack,cover⟩ := tiles
  obtain ⟨i,j,x,y,touch,long⟩ := inc t ht perm m p con pack cover
  let a := Fan.vertex 10 i.val
  let b := Fan.vertex 10 (i.val+1)
  let f := Fan.dot (Fan.normal 10 i.val)
  let c := Real.cos (Fan.halfStep 10)
  obtain ⟨hab,chord⟩ := polygonSide_chord 10 (by decide) i
  obtain ⟨hf,sup,face⟩ := polygonSide_exposed 10 (by decide) i
  have belongs : (p j).region ⊆ polygon 10 := by rw [← cover]; exact Set.subset_iUnion _ j
  have onLine : (p j).region ∩ {v | f v = c} = segment ℝ x y := by
    change (p j).region ∩ segment ℝ a b = segment ℝ x y at touch
    change polygon 10 ∩ {v | f v=c} = segment ℝ a b at face
    rw [← touch,← face]
    ext v
    exact ⟨fun h => ⟨h.1,belongs h.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  have angle : Real.pi*(decagonKey.a:ℝ)/(decagonKey.denominator:ℝ) = Real.pi/10 := by
    norm_num [decagonKey]
  have sine : 0 < Real.sin (Real.pi/10) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨u,v,w,hpos,he⟩ := marked_side_counts decagonKey t ht perm p con pack cover a b hab f hf c
    sup face j x y onLine (by rwa [angle]) (by rw [angle]; exact mul_nonneg (t.sineScale_spec ht).1.le sine.le)
  refine ⟨u,v,w,by positivity,by positivity,by positivity,by exact_mod_cast hpos,?_⟩
  push_cast
  rw [← he]
  change (Real.sqrt (squaredDistance a b))^2 = _
  rw [Real.sq_sqrt (by unfold squaredDistance; positivity)]
  exact chord

end RegularPolygonTiling
