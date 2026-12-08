module

public import RegularPolygonTiling.Geometry

@[expose] public section

noncomputable section
namespace RegularPolygonTiling.Fan

/-- Scalar product in the coordinates used by the tiling definition. -/
def dot (p : Point) : Point →ₗ[ℝ] ℝ where
  toFun x := p.1*x.1 + p.2*x.2
  map_add' x y := by dsimp; ring
  map_smul' a x := by dsimp; ring

def det (a b : Point) : ℝ := a.1*b.2 - a.2*b.1
def ray (a : ℝ) : Point := (Real.cos a, Real.sin a)
def halfStep (n : ℕ) := Real.pi / (n : ℝ)
theorem twoAtLeastTwo : Nat.AtLeastTwo 2 := inferInstance

def start (n i : ℕ) :=
  letI := twoAtLeastTwo
  (i : ℝ) * (2 * halfStep n)
def vertex (n i : ℕ) := ray (start n i)
def normal (n i : ℕ) := ray (start n i + halfStep n)
def mid (a b : Point) : Point := ((a.1+b.1)/2,(a.2+b.2)/2)
def triangle (a b : Point) : Triangle := ⟨0,a,b⟩

theorem barycentric (a b x : Point) :
    x ∈ (triangle a b).region ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ x = s • a + t • b := by
  let S : Set Point := {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ x = s • a + t • b}
  constructor
  · intro hx
    refine (show (triangle a b).region ⊆ S from ?_) hx
    apply convexHull_min
    · intro y hy
      simp only [triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · rintro y ⟨s,t,hs,ht,hst,rfl⟩ z ⟨u,v,hu,hv,huv,rfl⟩ p q hp hq hpq
      refine ⟨p*s+q*u, p*t+q*v, by positivity, by positivity, ?_, ?_⟩
      · nlinarith [mul_nonneg hp (sub_nonneg.mpr hst), mul_nonneg hq (sub_nonneg.mpr huv)]
      · ext <;> dsimp <;> ring
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    let w : Fin 3 → ℝ := ![1-s-t,s,t]
    let p : Fin 3 → Point := ![0,a,b]
    have hc := (convex_convexHull ℝ ({0,a,b} : Set Point)).sum_mem
      (t := Finset.univ) (w := w) (z := p)
      (by intro i _; fin_cases i <;> simp [w] <;> linarith)
      (by simp [w,Fin.sum_univ_succ])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp [p])
    simpa [triangle, Triangle.region, w, p, Fin.sum_univ_succ] using hc

/-- Two closed pieces separated by a nonconstant linear functional have
disjoint interiors, even if the line is shared by whole edges. -/
theorem separate (f : Point →ₗ[ℝ] ℝ) (a b : Set Point) (v : Point)
    (hv : 0 < f v) (ha : ∀ x ∈ a, f x ≤ 0) (hb : ∀ x ∈ b, 0 ≤ f x) :
    Disjoint (interior a) (interior b) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hfx : f x = 0 := le_antisymm (ha x (interior_subset hx)) (hb x (interior_subset hy))
  let path : ℝ → Point := fun t => x + t • v
  have hc : Continuous path := by dsimp [path]; fun_prop
  have ho : IsOpen (path ⁻¹' interior a) := isOpen_interior.preimage hc
  have hz : (0 : ℝ) ∈ path ⁻¹' interior a := by simpa [path] using hx
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have hm : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hneg := ha _ (interior_subset (hsub hm))
  change f (x + (ε/2) • v) ≤ 0 at hneg
  rw [map_add, map_smul, hfx, zero_add, smul_eq_mul] at hneg
  exact (not_lt_of_ge hneg) (mul_pos (by positivity) hv)

theorem mid_split (a b x : Point) :
    x ∈ (triangle a b).region ↔
      x ∈ (triangle a (mid a b)).region ∨ x ∈ (triangle b (mid a b)).region := by
  simp only [barycentric]
  constructor
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    rcases le_total t s with h|h
    · left
      exact ⟨s-t,2*t,by linarith,by linarith,by linarith,
        by ext <;> dsimp [mid] <;> ring⟩
    · right
      exact ⟨t-s,2*s,by linarith,by linarith,by linarith,
        by ext <;> dsimp [mid] <;> ring⟩
  · rintro (⟨s,t,hs,ht,hst,rfl⟩ | ⟨s,t,hs,ht,hst,rfl⟩)
    · exact ⟨s+t/2,t/2,by linarith,by linarith,by linarith,
        by ext <;> dsimp [mid] <;> ring⟩
    · exact ⟨t/2,s+t/2,by linarith,by linarith,by linarith,
        by ext <;> dsimp [mid] <;> ring⟩

theorem mid_disjoint (a b : Point) (h : 0 < det a b) :
    Disjoint (interior (triangle a (mid a b)).region)
      (interior (triangle b (mid a b)).region) := by
  let f := dot (-(a.2+b.2), a.1+b.1)
  have fa : f a = -det a b := by dsimp [f,dot,det]; ring
  have fb : f b = det a b := by dsimp [f,dot,det]; ring
  have fm : f (mid a b) = 0 := by dsimp [f,dot,mid]; ring
  apply separate f _ _ b (by rwa [fb])
  · intro x hx
    obtain ⟨s,t,hs,_,_,rfl⟩ := (barycentric _ _ _).1 hx
    simp only [map_add, map_smul, smul_eq_mul, fa, fm, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
  · intro x hx
    obtain ⟨s,t,hs,_,_,rfl⟩ := (barycentric _ _ _).1 hx
    simp only [map_add, map_smul, smul_eq_mul, fb, fm, mul_zero, add_zero]
    exact mul_nonneg hs h.le

@[simp] theorem dot_ray (a b : ℝ) : dot (ray a) (ray b) = Real.cos (a-b) := by
  exact (Real.cos_sub a b).symm

@[simp] theorem det_ray (a b : ℝ) : det (ray a) (ray b) = Real.sin (b-a) := by
  simp [det, ray, Real.sin_sub]
  ring

theorem step_bounds (n : ℕ) (hn : 3 ≤ n) :
    0 < halfStep n ∧ 2*halfStep n < Real.pi ∧ (n : ℝ) * (2*halfStep n) = 2*Real.pi := by
  have hn' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2<n by omega)
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨by unfold halfStep; positivity, ?_, ?_⟩
  · unfold halfStep
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    nlinarith [mul_pos (sub_pos.mpr hn') Real.pi_pos]
  · unfold halfStep
    field_simp [hpos.ne']

theorem start_succ (n i : ℕ) : start n (i+1) = start n i + 2*halfStep n := by
  simp [start, add_mul]

theorem ray_period (a : ℝ) : ray (a+2*Real.pi) = ray a := by
  simp [ray, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem cos_away {h t : ℝ} (hh : 0 ≤ h) (lo : h ≤ t) (hi : t ≤ 2*Real.pi-h) :
    Real.cos t ≤ Real.cos h := by
  by_cases ht : t ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hh ht lo
  · rw [← Real.cos_two_pi_sub t]
    apply Real.cos_le_cos_of_nonneg_of_le_pi hh <;> linarith

/-- The line perpendicular to an edge midpoint normal supports every polygon vertex. -/
theorem chord_support {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    dot (normal n i.val) (vertex n j.val) ≤ Real.cos (halfStep n) := by
  obtain ⟨hh,_,hturn⟩ := step_bounds n hn
  let h := halfStep n
  simp only [normal,vertex,dot_ray]
  change Real.cos (start n i.val + h - start n j.val) ≤ Real.cos h
  unfold start
  have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n by omega)
  have hj : (j.val : ℝ)+1 ≤ n := by exact_mod_cast (show j.val+1 ≤ n by omega)
  have hi0 : (0 : ℝ) ≤ i.val := by positivity
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  by_cases hle : j.val ≤ i.val
  · have hj' : (j.val : ℝ) ≤ i.val := by exact_mod_cast hle
    apply cos_away hh.le
    · nlinarith [mul_nonneg (sub_nonneg.mpr hj') hh.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n:ℝ)-i.val-1+j.val) hh.le,
        show (n:ℝ)*(2*h) = 2*Real.pi from hturn]
  · have hj' : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val by omega)
    rw [← Real.cos_neg]
    apply cos_away hh.le
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (j.val:ℝ)-i.val-1) hh.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n:ℝ)-j.val+i.val) hh.le,
        show (n:ℝ)*(2*h) = 2*Real.pi from hturn]

theorem edge_projections (n i : ℕ) :
    dot (normal n i) (vertex n i) = Real.cos (halfStep n) ∧
    dot (normal n i) (vertex n (i+1)) = Real.cos (halfStep n) := by
  simp only [normal, vertex, dot_ray, start_succ]
  constructor
  · congr 1
    ring
  · rw [show start n i+halfStep n-(start n i+2*halfStep n) = -halfStep n by ring, Real.cos_neg]

end RegularPolygonTiling.Fan
