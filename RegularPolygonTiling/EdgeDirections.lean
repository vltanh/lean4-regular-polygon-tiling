module

public import RegularPolygonTiling.TileAdjacency
public import RegularPolygonTiling.PolygonCornerAngle
public import RegularPolygonTiling.RadialFans

@[expose] public section
noncomputable section
namespace RegularPolygonTiling.ConjugateTiling
open Fan Set MismatchRouting

def mesh (k : Key) := 4*k.sides*k.denominator

/-- The positive directions occurring in a dissection form a single
cyclotomic grid, independent of how consecutive tiles overlap. -/
def OnGrid (k : Key) (w : Point) : Prop :=
  ∃ t : ℤ,∃ r : ℝ,0 < r ∧ w=r • ray ((t:ℝ)*(2*Real.pi/(mesh k:ℝ)))

private theorem OnGrid.smul {k : Key} (hp : 0 < mesh k) {w : Point} (hw : OnGrid k w)
    {s : ℝ} (hs : s≠0) : OnGrid k (s • w) := by
  obtain ⟨t,r,rp,rfl⟩ := hw
  let b := (2*Real.pi/(mesh k:ℝ))
  have mpos : (0:ℝ) < mesh k := by exact_mod_cast hp
  rcases lt_or_gt_of_ne hs with neg|pos
  · refine ⟨t+(mesh k/2:ℕ),-(s*r),neg_pos.mpr (mul_neg_of_neg_of_pos neg rp),?_⟩
    have dvd : 2∣mesh k := ⟨2*k.sides*k.denominator,by dsimp [mesh]; ring⟩
    have even : mesh k=2*(mesh k/2) := by omega
    have halved : ((mesh k/2:ℕ):ℝ)*b=Real.pi := by
      have eq : (mesh k:ℝ)=2*((mesh k/2:ℕ):ℝ) := by exact_mod_cast even
      dsimp [b]
      field_simp [mpos.ne'] <;> nlinarith only [eq,congrArg (fun s : ℝ => s*Real.pi) eq]
    change s • (r • ray ((t:ℝ)*b)) = _ • ray (_*b)
    rw [Int.cast_add,Int.cast_natCast,add_mul,halved,smul_smul]
    apply Prod.ext <;> simp [ray,Real.cos_add_pi,Real.sin_add_pi]
  · exact ⟨t,s*r,mul_pos pos rp,by rw [smul_smul]⟩

private theorem OnGrid.reverse {k : Key} (hp : 0 < mesh k) {x y : Point} (h : OnGrid k (y-x)) :
    OnGrid k (x-y) := by simpa using h.smul hp (s:=-1) (by norm_num)

private theorem OnGrid.parallel {k : Key} (hp : 0 < mesh k) (f : Point →ₗ[ℝ] ℝ)
    (nf : f≠0) {w u : Point} (grid : OnGrid k w) (fw : f w=0) (nz : u≠0) (fu : f u=0) :
    OnGrid k u := by
  obtain ⟨z,r,rp,wr⟩ := grid
  let θ := (z:ℝ)*(2*Real.pi/(mesh k:ℝ))
  have proj : f (ray θ)=0 := by
    rw [wr,map_smul,smul_eq_mul] at fw
    exact (mul_eq_zero.mp fw).resolve_left rp.ne'
  have nzθ : ray θ≠0 := by
    intro h
    have x := congrArg Prod.fst h; have y := congrArg Prod.snd h
    change Real.cos θ=0 at x; change Real.sin θ=0 at y
    nlinarith [Real.sin_sq_add_cos_sq θ]
  obtain ⟨q,qeq⟩ := same_normal f (lineNormal θ) nf (ray θ) nzθ proj (by dsimp [lineNormal,dot,ray]; ring)
  have normal : lineNormal θ u=0 := by rw [qeq,fu,mul_zero]
  let s := dot (ray θ) u
  have fact : u=s • ray θ := by
    apply Prod.ext
    · dsimp [s,dot,ray,lineNormal] at normal ⊢
      linear_combination -u.1*(Real.sin_sq_add_cos_sq θ)-Real.sin θ*normal
    · dsimp [s,dot,ray,lineNormal] at normal ⊢
      linear_combination -u.2*(Real.sin_sq_add_cos_sq θ)+Real.cos θ*normal
  have nonzero : s≠0 := by intro zero; rw [zero,zero_smul] at fact; exact nz fact
  rw [fact]
  exact (show OnGrid k (ray θ) from ⟨z,1,one_pos,by simp [θ]⟩).smul hp nonzero

private theorem turn {k : Key} (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (i : Fin d.count) {x y z : Point} (edge : IsTileEdge (d.pieces i) x y z)
    (grid : OnGrid k (y-x)) (nd : (d.pieces i).nondegenerate) : OnGrid k (z-x) := by
  obtain ⟨p,ab,bc,total⟩ := key
  have dp : 0 < k.denominator := by omega
  obtain ⟨t,l,lp,ey⟩ := grid
  let b := 2*Real.pi/(mesh k:ℝ)
  let θ := (t:ℝ)*b
  have memb := (ordered_angles edge).mem_iff.mp (show angleAt x y z∈[angleAt x y z,angleAt y z x,angleAt z x y] by simp)
  rw [angles_sss (d.congruent i),d.angles] at memb
  simp [Key.angles,Key.rationals] at memb
  obtain ⟨a,ap,ad,az⟩ : ∃ a : ℕ, 0 < a ∧ a < k.denominator ∧ angleAt x y z=(a:ℝ)/k.denominator := by
    rcases memb with h|h|h
    · exact ⟨k.a,p,by omega,h⟩
    · exact ⟨k.b,by omega,by omega,h⟩
    · exact ⟨k.c,by omega,by omega,h⟩
  have pp : (0:ℝ) < k.denominator := by exact_mod_cast dp
  have ar : (0:ℝ) < a := by exact_mod_cast ap
  have dr : (a:ℝ) < k.denominator := by exact_mod_cast ad
  have ne : x≠z := by
    rintro rfl; exact (RadialFans.edge_det edge nd) (by simp [det])
  let sign : ℝ := if 0 ≤ det (ray θ) (z-x) then 1 else -1
  have sgn : sign=1 ∨ sign= -1 := by dsimp [sign]; split <;> simp
  obtain ⟨h,hp,eq⟩ := apex_direction x y z θ l sign lp sgn ey (by dsimp [sign]; split <;> simp_all <;> linarith)
    ((a:ℝ)/k.denominator) az (div_pos ar pp) ((div_lt_one pp).mpr dr) (Or.inl (LocalAngles.pos_length ne))
  have np : (k.sides:ℝ)≠0 := by exact_mod_cast (show k.sides≠0 by omega)
  have shift : ((2*k.sides*a:ℕ):ℝ)*b=Real.pi*((a:ℝ)/k.denominator) := by
    dsimp [b,mesh]; push_cast; field_simp [np,pp.ne']; ring
  rcases sgn with pos|neg
  · refine ⟨t+(2*k.sides*a:ℕ),h,hp,?_⟩
    change z-x=h • ray (_*b)
    have er : (((t:ℤ)+(2*k.sides*a:ℕ):ℤ):ℝ)*b=θ+Real.pi*((a:ℝ)/k.denominator) := by
      rw [Int.cast_add,Int.cast_natCast,add_mul,shift]
    rw [er]; simpa [pos] using eq
  · refine ⟨t-(2*k.sides*a:ℕ),h,hp,?_⟩
    change z-x=h • ray (_*b)
    have er : (((t:ℤ)-(2*k.sides*a:ℕ):ℤ):ℝ)*b=θ-Real.pi*((a:ℝ)/k.denominator) := by
      rw [Int.cast_sub,Int.cast_natCast,sub_mul,shift]
    rw [er]; simpa [neg,sub_eq_add_neg] using eq

private theorem reverse_edge {t : Triangle} {x y z : Point} (e : IsTileEdge t x y z) : IsTileEdge t y x z :=
  (List.Perm.swap _ _ _).trans e

/-- All six directed edges follow as soon as one of them does. -/
private theorem from_one_edge {k : Key} (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator)
    (i : Fin d.count) (nd : (d.pieces i).nondegenerate) {x y z : Point} (e : IsTileEdge (d.pieces i) x y z)
    (h : OnGrid k (y-x)) : ∀ u v w,IsTileEdge (d.pieces i) u v w → OnGrid k (v-u) := by
  have mp : 0 < mesh k := by
    obtain ⟨p,ab,bc,s⟩ := key
    have pn : 0 < k.sides := by omega
    have pd : 0 < k.denominator := by omega
    dsimp [mesh]; positivity
  have yx := h.reverse mp
  have zx := turn d hn key i e h nd
  have zy := turn d hn key i (reverse_edge e) yx nd
  have hz := zx.reverse mp; have hy := zy.reverse mp
  intro u v w edge
  have perm := edge.trans e.symm
  rcases perm3 perm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption

/-- Every ordered side vector of every actual tile has a positive
length and an integral direction on the grid of order 4nD. -/
theorem edge_directions {k : Key} (d : LabelledDissection k) (hn : 3 ≤ k.sides)
    (key : 0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧ k.a+k.b+k.c=k.denominator) :
    ∀ i x y z,IsTileEdge (d.pieces i) x y z → OnGrid k (y-x) := by
  classical
  let n := k.sides
  let realD : RealDissection n := ⟨d.prototype,d.nd,d.count,d.positive,d.pieces,d.congruent,d.disjoint,d.covers⟩
  have dp : 0 < k.denominator := by obtain ⟨_,_,_,_⟩ := key; omega
  have np : 0 < n := by omega
  have hp : 0 < mesh k := by dsimp [mesh]; positivity
  apply propagate realD (fun i => ∀ x y z,IsTileEdge (d.pieces i) x y z → OnGrid k (y-x))
  · let j : Fin n := ⟨0,np⟩
    let A := vertex n 0
    let B := vertex n 1
    let L : ℝ →ᵃ[ℝ] Point := AffineMap.lineMap A B
    obtain ⟨nf,sup,face⟩ := polygonSide_exposed n hn j
    let P : ChordPartition d.pieces A B := Classical.choice (chordPartition_exists d.prototype d.nd
      d.pieces d.congruent d.disjoint d.covers A B (polygonSide_chord n hn j).1 _ nf _ sup face)
    obtain ⟨i,lo,hi⟩ := P.extends_right 0 le_rfl zero_lt_one
    have li := lt_of_le_of_lt lo hi
    obtain ⟨z,edge,_⟩ := P.tileEdge i li
    have bh := LocalAngles.ray_mid_chord (halfStep n) (halfStep n)
    have chord : B-A=(2*Real.sin (halfStep n)) • ray (halfStep n+Real.pi/2) := by
      simpa [A,B,vertex,start,zero_mul,sub_self,two_mul] using bh
    have dt : L (P.hi i)-L (P.lo i)=(P.hi i-P.lo i) • (B-A) := by
      dsimp [L]
      rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
      apply Prod.ext <;> dsimp <;> ring
    have angle : (((2+n)*k.denominator:ℕ):ℝ)*(2*Real.pi/(mesh k:ℝ))=halfStep n+Real.pi/2 := by
      dsimp [mesh,halfStep,n]; push_cast
      field_simp [show (k.sides:ℝ)≠0 by exact_mod_cast np.ne',show (k.denominator:ℝ)≠0 by exact_mod_cast dp.ne']; ring
    refine ⟨i,from_one_edge d hn key i (EdgeIndex.nd realD i) edge ?_⟩
    obtain ⟨hl,hu,_⟩ := step_bounds n hn
    refine ⟨((2+n)*k.denominator:ℕ),(P.hi i-P.lo i)*(2*Real.sin (halfStep n)),?_,?_⟩
    · exact mul_pos (sub_pos.mpr li) (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hl (by linarith)))
    · change L (P.hi i)-L (P.lo i)=_ • ray _
      rw [dt,chord,smul_smul,Int.cast_natCast,angle]
  · intro i j gi adj
    by_cases eq : i=j
    · simpa [eq] using gi
    obtain ⟨f,nf,c,⟨x,y,z,edge,fx,fy⟩,⟨u,v,w,next,fu,fv⟩⟩ :=
      touching_edges (EdgeIndex.nd realD i) (EdgeIndex.nd realD j) (d.disjoint i j eq) adj
    apply from_one_edge d hn key j (EdgeIndex.nd realD j) next
    exact (gi x y z edge).parallel hp f nf (by rw [map_sub,fy,fx,sub_self])
      (by intro zero; exact (RadialFans.edge_det next (EdgeIndex.nd realD j)) (by rw [zero]; simp [det]))
      (by rw [map_sub,fv,fu,sub_self])

/-- The reference fan has radial directions at integral multiples of its
central angle and boundary directions at the associated chord tangents. -/
theorem fan_edge_directions (k : Key) (hn : 3 ≤ k.sides) (dp : 0 < k.denominator) (i : ℕ)
    {x y z : Point} (edge : IsTileEdge (triangle (vertex k.sides i) (vertex k.sides (i+1))) x y z) :
    OnGrid k (y-x) := by
  let n := k.sides
  have np : 0 < k.sides := by omega
  have mp : 0 < mesh k := by dsimp [mesh]; positivity
  have dn : (k.denominator:ℝ)≠0 := by exact_mod_cast dp.ne'
  have nn : (k.sides:ℝ)≠0 := by exact_mod_cast np.ne'
  have radial (i : ℕ) : OnGrid k (vertex n i-(0:Point)) := by
    have eq : ((4*k.denominator*i:ℕ):ℝ)*(2*Real.pi/(mesh k:ℝ))=start n i := by
      dsimp [start,halfStep,n,mesh]; push_cast; field_simp [dn,nn] <;> ring
    refine ⟨(4*k.denominator*i:ℕ),1,one_pos,?_⟩
    rw [Int.cast_natCast,eq,one_smul,sub_zero]; rfl
  have chord : OnGrid k (vertex n (i+1)-vertex n i) := by
    let h := halfStep n
    let a := start n i
    have eq : (((4*i+2+n)*k.denominator:ℕ):ℝ)*(2*Real.pi/(mesh k:ℝ))=a+h+Real.pi/2 := by
      dsimp [a,h,start,halfStep,n,mesh]; push_cast; field_simp [dn,nn]; ring
    obtain ⟨p,b,_⟩ := step_bounds n hn
    refine ⟨((4*i+2+n)*k.denominator:ℕ),2*Real.sin h,mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi p (by linarith)),?_⟩
    rw [Int.cast_natCast,eq]
    simpa only [show (a+h)-h=a by ring,show (a+h)+h=a+2*h by ring,vertex,start_succ,h,a]
      using LocalAngles.ray_mid_chord (a+h) h
  have u := radial i; have v := radial (i+1)
  have un := u.reverse mp; have vn := v.reverse mp; have cn := chord.reverse mp
  change [x,y,z].Perm [0,vertex n i,vertex n (i+1)] at edge
  rcases perm3 edge with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption

end RegularPolygonTiling.ConjugateTiling
