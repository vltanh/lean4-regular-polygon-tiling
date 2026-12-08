module

public import RegularPolygonTiling.ExtraAreaData
public import RegularPolygonTiling.ConjugateArea

@[expose] public section
namespace RegularPolygonTiling

private structure PositiveAreaCertificate where
  key : Key
  row : Row
  table : Area.Table

private def PositiveAreaCertificate.record (c : PositiveAreaCertificate) : Record :=
  ⟨c.key,[c.row],[]⟩

private def certs : List PositiveAreaCertificate := [
  ⟨⟨9, 1, 3, 5, 9⟩, ⟨2, 5, 2, 9, 7, 9⟩, ⟨[9, 6], [⟨[(1, -3), (4, 2)], 9⟩]⟩⟩,
  ⟨⟨10, 2, 7, 11, 20⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨[20, 8], [⟨[(0, -1), (1, -2), (3, -2), (4, -1), (6, 1)], 20⟩]⟩⟩,
  ⟨⟨10, 3, 7, 20, 30⟩, ⟨1, 1, 1, 1, 1, 3⟩, ⟨[30, 20, 12], [⟨[(0, -8), (1, -5), (2, -6), (3, -10), (4, -19), (6, -4)], 200⟩]⟩⟩,
  ⟨⟨12, 1, 3, 8, 12⟩, ⟨1, 4, 1, 10, 1, 15⟩, ⟨[12, 8], [⟨[(0, -2), (1, -2), (2, -3), (5, 2)], 24⟩]⟩⟩,
  ⟨⟨18, 3, 4, 11, 18⟩, ⟨1, 1, 1, 1, 1, 2⟩, ⟨[18, 12], [⟨[(0, -2), (1, -6), (2, 2), (3, 3), (8, -4)], 108⟩]⟩⟩,
  ⟨⟨21, 1, 9, 11, 21⟩, ⟨7, 7, 7, 7, 5, 12⟩, ⟨[21, 14, 6], [⟨[(0, -1), (2, 1), (3, 6), (4, -3), (5, -2)], 21⟩]⟩⟩,
  ⟨⟨24, 1, 7, 16, 24⟩, ⟨1, 1, 1, 1, 1, 3⟩, ⟨[24, 16], [⟨[(0, -2), (2, -3), (3, -4), (10, 3)], 96⟩]⟩⟩,
  ⟨⟨60, 1, 19, 40, 60⟩, ⟨1, 1, 1, 1, 1, 3⟩, ⟨[60, 40, 24], [⟨[(0, 1), (2, -6), (3, -4), (4, 7), (12, 4)], 240⟩]⟩⟩,
  ⟨⟨60, 11, 20, 29, 60⟩, ⟨1, 1, 2, 1, 1, 2⟩, ⟨[60, 40, 24], [⟨[(0, 2), (2, -7), (5, 3), (12, 3)], 540⟩]⟩⟩
]

/-- Every displayed row has strictly positive coefficients and is a verified
integer Fourier combination of the conjugate area equations. -/
private def PositiveAreaCertificate.check (c : PositiveAreaCertificate) : Bool :=
  Area.tableOK c.record c.table && decide (0 < c.row.aa ∧ 0 < c.row.ab ∧ 0 < c.row.ac ∧
    0 < c.row.bb ∧ 0 < c.row.bc ∧ 0 < c.row.cc ∧ 3 ≤ c.key.sides ∧
    0 < c.key.a ∧ c.key.a ≤ c.key.b ∧ c.key.b ≤ c.key.c ∧ c.key.a+c.key.b+c.key.c=c.key.denominator)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem certificates_valid : certs.all PositiveAreaCertificate.check = true := by decide

private theorem certified_impossible (k : Key) (hk : k ∈ certs.map PositiveAreaCertificate.key) :
    ¬ Realizes k.sides k.angles := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
  obtain ⟨htab,hdata⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certificates_valid c hc)
  obtain ⟨a,b,d,e,f,g,n,key⟩ := of_decide_eq_true hdata
  rintro ⟨t,nd,angles,tiles⟩
  obtain ⟨u,v,w,hu,hv,hw,hpos,chord⟩ := firstSide_counts c.key n t nd angles tiles
  obtain ⟨m,hm,area⟩ := tiles_sine_area c.key n t nd angles tiles
  have eqn := Area.cyclotomic_of_side_area c.key (by omega) key u v w
    ⟨m,t.sineScale,hm,(t.sineScale_spec nd).1,chord,area⟩
  have vanishes := Area.rows_of_checked_table c.record c.table htab u v w eqn c.row (by simp [PositiveAreaCertificate.record])
  exact (positive_eval c.row ⟨a,b,d,e,f,g⟩ u v w hu hv hw hpos).ne' vanishes

private theorem certified_keys :
    extraAreaKeys ++ largeAreaKeys = certs.map PositiveAreaCertificate.key := by decide

/-- All seven additional triangles in the finite corner-unrestricted search
are impossible in a Euclidean dissection by congruent triangles. -/
theorem extra_area_impossible (k : Key) (hk : k ∈ extraAreaKeys) :
    ¬ Realizes k.sides k.angles := by
  apply certified_impossible
  rw [← certified_keys]
  exact List.mem_append_left _ hk

/-- At order sixty the two additional rational shapes passing the
conjugate-area and vertex-balance tests both have impossible area rows. -/
theorem large_area_impossible (k : Key) (hk : k ∈ largeAreaKeys) :
    ¬ Realizes k.sides k.angles := by
  apply certified_impossible
  rw [← certified_keys]
  exact List.mem_append_right _ hk

end RegularPolygonTiling
