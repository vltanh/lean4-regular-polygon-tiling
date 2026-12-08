module

public import RegularPolygonTiling.CutCoordinates

@[expose] public section
noncomputable section
namespace RegularPolygonTiling
open LocalAngles MeasureTheory Set
open scoped ENNReal

private theorem angular_cap (K : Set Point) (x : Point) : (angularMeasure K x).toReal ≤ 2*Real.pi := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  have le : angularMeasure K x ≤ ENNReal.ofReal (2*Real.pi) := by
    rw [angularMeasure,← AddCircle.measure_univ]
    exact measure_mono (subset_univ _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem counts_present {n : ℕ} (d : RealDissection n) (x : Point)
    (vertex : ∃ i, x∈(d.pieces i).vertices) :
    0 < (vertexCounts d.pieces x).p ∨ 0 < (vertexCounts d.pieces x).q ∨ 0 < (vertexCounts d.pieces x).r := by
  classical
  obtain ⟨i,atI⟩ := vertex
  simp only [Triangle.vertices,mem_insert_iff,mem_singleton_iff] at atI
  have poss (g : Fin d.count → Point) (eq : g i=x) :
      0 < (Finset.univ.filter (fun j => g j=x)).card := Finset.card_pos.mpr ⟨i,by simp [eq]⟩
  rcases atI with h|h|h
  · exact Or.inl (poss _ h.symm)
  · exact Or.inr (Or.inl (poss _ h.symm))
  · exact Or.inr (Or.inr (poss _ h.symm))

/-- A genuine tile vertex can lie in the relative interior of a side of at
most one other tile. This includes vertices anywhere on the polygon. -/
theorem passing_tile_unique {n : ℕ} (d : RealDissection n) (x : Point)
    (vertex : ∃ i, x∈(d.pieces i).vertices) : (passingTiles d x).card ≤ 1 := by
  obtain ⟨a,b,c,_⟩ := angle_data d.prototype d.nd
  have aa := (mul_pos_iff_of_pos_left Real.pi_pos).mp a
  have bb := (mul_pos_iff_of_pos_left Real.pi_pos).mp b
  have cc := (mul_pos_iff_of_pos_left Real.pi_pos).mp c
  have pos : 0 < (vertexCounts d.pieces x).realWeight d.prototype := by
    unfold Counts.realWeight
    rcases counts_present d x vertex with h|h|h <;> positivity
  obtain ⟨m,cnt,eq⟩ := real_weight_with_passing_tiles d x
  have cap := angular_cap (polygon n) x
  by_contra! two
  have mm : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  rw [eq] at cap
  nlinarith [mul_pos Real.pi_pos pos,mul_le_mul_of_nonneg_left mm Real.pi_pos.le]

/-- At an interior T-junction whose three vertex multiplicities agree, they
are all one. The other half-turn belongs to its unique passing tile. -/
theorem normal_junction_counts {n : ℕ} (d : RealDissection n) (x : Point)
    (vertex : ∃ i, x∈(d.pieces i).vertices) (pass : (passingTiles d x).Nonempty)
    (ab : (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).q)
    (ac : (vertexCounts d.pieces x).p=(vertexCounts d.pieces x).r) :
    (vertexCounts d.pieces x).p=1 ∧ (vertexCounts d.pieces x).q=1 ∧ (vertexCounts d.pieces x).r=1 := by
  let k := (vertexCounts d.pieces x).p
  have lo : 0 < k := by
    have h := counts_present d x vertex
    rwa [← ab,← ac,or_self,or_self] at h
  have wt : (vertexCounts d.pieces x).realWeight d.prototype=(k:ℝ) := by
    unfold Counts.realWeight
    rw [← ab,← ac]
    linear_combination (k:ℝ)*(triangle_angle_sum d.prototype d.nd)
  obtain ⟨m,cnt,eq⟩ := real_weight_with_passing_tiles d x
  rw [wt] at eq
  have cap := angular_cap (polygon n) x
  rw [eq] at cap
  have add : (k:ℝ)+m ≤ 2 := (mul_le_mul_iff_right₀ Real.pi_pos).mp (by linarith only [cap])
  have ad : k+m ≤ 2 := by exact_mod_cast add
  have p := Finset.card_pos.mpr pass
  have one : k=1 := by omega
  exact ⟨one,ab ▸ one,ac ▸ one⟩

end RegularPolygonTiling
