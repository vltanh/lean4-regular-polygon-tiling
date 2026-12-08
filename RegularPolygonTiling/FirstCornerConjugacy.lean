module

public import RegularPolygonTiling.CornerResidues
public import RegularPolygonTiling.TriangleCurrents
public import RegularPolygonTiling.StarCorner

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.ConjugateTiling
open Fan CornerWinding

/-- Each incident labelled angle contributes its transformed angle at the
chosen corner. Every other triangle contributes a nonnegative current there. -/
private theorem incident_lower (k : Key) (d : LabelledDissection k) (j : ℕ) (φ : Point → Point)
    (h : TileImageSpec k d j φ) (x : Point) :
    let v := vertexCounts d.pieces x
    v.p*residueAngle k j k.a+v.q*residueAngle k j k.b+v.r*residueAngle k j k.c ≤
      ∑ i,current (increment (φ x)) (imageTriangle φ (d.pieces i)) := by
  classical
  let P (i : Fin d.count) := if (d.pieces i).p=x then residueAngle k j k.a else 0
  let Q (i : Fin d.count) := if (d.pieces i).q=x then residueAngle k j k.b else 0
  let R (i : Fin d.count) := if (d.pieces i).r=x then residueAngle k j k.c else 0
  have each (i : Fin d.count) : P i+Q i+R i ≤ current (increment (φ x)) (imageTriangle φ (d.pieces i)) := by
    let u := d.pieces i
    let t := imageTriangle φ u
    have positive := h.tileSign i
    have tn : t.nondegenerate := sub_ne_zero.mp (fun e => by
      change t.cross = 0 at e
      change t.cross*u.cross > 0 at positive; rw [e,zero_mul] at positive; exact (lt_irrefl 0) positive)
    have un : u.cross≠0 := fun e => by
      change t.cross*u.cross > 0 at positive; rw [e,mul_zero] at positive; exact (lt_irrefl 0) positive
    have pq : u.p≠u.q := fun eq => un (by unfold Triangle.cross; rw [eq]; ring)
    have qr : u.q≠u.r := fun eq => un (by unfold Triangle.cross; rw [eq]; ring)
    have pr : u.p≠u.r := fun eq => un (by unfold Triangle.cross; rw [eq]; ring)
    have angles : angleAt t.p t.q t.r=residueAngle k j k.a ∧
        angleAt t.q t.r t.p=residueAngle k j k.b ∧ angleAt t.r t.p t.q=residueAngle k j k.c := by
      simpa [Triangle.angles] using h.tileAngles i
    change (if u.p=x then _ else 0)+(if u.q=x then _ else 0)+(if u.r=x then _ else 0) ≤ current (increment (φ x)) t
    by_cases p : u.p=x
    · rw [← p]
      simpa [pq.symm,pr.symm,show φ u.p=t.p from rfl,current_at_first t tn,angles.1]
    by_cases q : u.q=x
    · rw [← q]
      simpa [pq,qr.symm,show φ u.q=t.q from rfl,current_at_second t tn,angles.2.1]
    by_cases r : u.r=x
    · rw [← r]
      simpa [pr,qr,show φ u.r=t.r from rfl,current_at_third t tn,angles.2.2]
    simpa [p,q,r] using current_nonnegative (φ x) t tn
  have fiber (f : Fin d.count → Point) (a : ℝ) :
      (∑ i, if f i=x then a else 0)=(((Finset.univ.filter (fun i => f i=x)).card : ℕ):ℝ)*a := by
    rw [← Finset.sum_filter]; simp [nsmul_eq_mul]
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simpa only [Finset.sum_add_distrib,P,Q,R,fiber,vertexCounts] using b

/-- Conjugacy at one fixed physical corner. The same corner works for every
unit and for arbitrary partial-edge contacts in the source dissection. -/
theorem first_corner_galois (k : Key) (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator) :
    GaloisCorner k (vertexCounts d.pieces (vertex k.sides 0)) := by
  have atCorner : vertex k.sides 0∈polygonCorners k.sides :=
    Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,rfl⟩
  apply galois_corner_of_bound k d hn key _ atCorner
  intro j unit half
  obtain ⟨φ,spec⟩ := tile_image_exists k d hn key j unit half
  have h := incident_lower k d j φ spec (vertex k.sides 0)
  rw [transformed_current_eq k d hn j φ spec (φ (vertex k.sides 0))] at h
  have fix : φ (vertex k.sides 0)=vertex k.sides 0 := by
    rw [spec.corner 0]
    simp [Fan.start,Fan.vertex,Fan.ray]
  have cp : j.Coprime k.sides := Nat.Coprime.of_dvd_right
    (show k.sides∣mesh k from ⟨4*k.denominator,by dsimp [mesh]; ring⟩) unit
  simpa only [fix,spec.corner,star_increment k.sides j hn cp half] using h

end RegularPolygonTiling.ConjugateTiling
