module

public import RegularPolygonTiling.Data

@[expose] public section

namespace RegularPolygonTiling

def pack (n : ℕ) (a b c : ℚ) : Key :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  let mid := a+b+c-lo-hi
  let d := Nat.lcm lo.den (Nat.lcm mid.den hi.den)
  let num := fun (z : ℚ) => z.num.natAbs * (d / z.den)
  ⟨n, num lo, num mid, num hi, d⟩

def Key.qa (k : Key) : ℚ := (k.a : ℚ)/k.denominator
def Key.qb (k : Key) : ℚ := (k.b : ℚ)/k.denominator
def Key.qc (k : Key) : ℚ := (k.c : ℚ)/k.denominator

theorem pack_swap (n : ℕ) (a b c : ℚ) : pack n b a c = pack n a b c := by
  simp only [pack, min_left_comm b a c, max_left_comm b a c, add_comm b a]

theorem pack_cycle (n : ℕ) (a b c : ℚ) : pack n c a b = pack n a b c := by
  have hl : min c (min a b) = min a (min b c) := by ac_rfl
  have hh : max c (max a b) = max a (max b c) := by ac_rfl
  have hs : c+a+b = a+b+c := by ring
  simp only [pack, hl, hh, hs]

def finiteOrders : List ℕ := [5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,30,42]

structure Counts where
  p : ℕ
  q : ℕ
  r : ℕ

def Counts.weight (v : Counts) (k : Key) : ℚ :=
  ((v.p*k.a + v.q*k.b + v.r*k.c : ℕ) : ℚ) / k.denominator

def Counts.differences (v : Counts) : ℤ × ℤ :=
  ((v.p : ℤ)-v.r, (v.q : ℤ)-v.r)

def cornerAngle (n : ℕ) : ℚ := 1 - 2/(n : ℚ)

/-- The integer form of the fractional-part conditions (K). The modulus
    d is a common multiple of the angular denominator and the polygon order. -/
def GaloisCorner (k : Key) (v : Counts) : Prop :=
  let n := k.sides
  let d := Nat.lcm n k.denominator
  ∀ j : Fin d, Nat.Coprime j.val d → 2*(j.val % n) < n →
    let a := (j.val*k.a*(d/k.denominator)) % d
    let b := (j.val*k.b*(d/k.denominator)) % d
    let c := (j.val*k.c*(d/k.denominator)) % d
    a+b+c = d ∧ n*(v.p*a + v.q*b + v.r*c) = d*(n-2*(j.val % n))

/-- Necessary conditions represented using actual counts. The Python
    checker relaxes the noncorner integer sums to a nonnegative real cone. -/
def AngleConditions (k : Key) : Prop :=
  0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧
  k.a+k.b+k.c = k.denominator ∧
  pack k.sides k.qa k.qb k.qc = k ∧
  ∃ (corners others : List Counts),
    corners.length = k.sides ∧
    (∀ v ∈ corners, 1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧
      v.weight k = cornerAngle k.sides ∧ GaloisCorner k v) ∧
    (∀ v ∈ others, v.weight k = 1 ∨ v.weight k = 2) ∧
    let all := corners ++ others
    ((all.map Counts.p).sum = (all.map Counts.q).sum ∧
     (all.map Counts.q).sum = (all.map Counts.r).sum) ∧
    (∃ v ∈ all, v.p ≠ v.q) ∧ (∃ v ∈ all, v.q ≠ v.r) ∧ (∃ v ∈ all, v.r ≠ v.p)

/-- Incidence conditions with a chosen extra condition at each corner. -/
def VertexConditionsWith (k : Key) (law : Counts → Prop) : Prop :=
  0 < k.a ∧ k.a ≤ k.b ∧ k.b ≤ k.c ∧
  k.a+k.b+k.c = k.denominator ∧
  pack k.sides k.qa k.qb k.qc = k ∧
  ∃ (corners others : List Counts),
    corners.length = k.sides ∧
    (∀ v ∈ corners, 1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧
      v.weight k = cornerAngle k.sides ∧ law v) ∧
    (∀ v ∈ others, v.weight k = 1 ∨ v.weight k = 2) ∧
    let all := corners ++ others
    ((all.map Counts.p).sum = (all.map Counts.q).sum ∧
     (all.map Counts.q).sum = (all.map Counts.r).sum) ∧
    (∃ v ∈ all, v.p ≠ v.q) ∧ (∃ v ∈ all, v.q ≠ v.r) ∧ (∃ v ∈ all, v.r ≠ v.p)

def TipShape (k : Key) : Prop :=
  let n : ℚ := k.sides
  k.rationals.Perm [1/n, 1/n, 1-2/n]

/-- One or two tile angles occupy a polygon corner. Whichever labels occur,
    at least one of the tile angles belongs to the three-element seed set. -/
theorem corner_seed (A B C δ : ℚ) (p q r : ℕ) (hlo : 1 ≤ p+q+r) (hhi : p+q+r ≤ 2)
    (hs : A+B+C = 1) (hc : (p:ℚ)*A+(q:ℚ)*B+(r:ℚ)*C = δ) :
    (A = δ ∨ 2*A = δ ∨ 1-A = δ) ∨
    (B = δ ∨ 2*B = δ ∨ 1-B = δ) ∨ (C = δ ∨ 2*C = δ ∨ 1-C = δ) := by
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  have hr : r ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;>
    norm_num at hlo hhi hc <;>
    first
    | left; left; linarith
    | left; right; left; linarith
    | left; right; right; linarith
    | right; left; left; linarith
    | right; left; right; left; linarith
    | right; left; right; right; linarith
    | right; right; left; linarith
    | right; right; right; left; linarith
    | right; right; right; right; linarith

theorem witness_bounds (A B C : ℚ) (p q r : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hC : B ≤ C) (hs : A+B+C = 1)
    (ht : (p:ℚ)*A+(q:ℚ)*B+(r:ℚ)*C ≤ 2) :
    (p:ℚ) ≤ 2/A ∧ (r:ℚ) ≤ 4/(1-A) := by
  have hc : 0 ≤ C := by linarith
  have hp : 0 ≤ (p:ℚ) := by positivity
  have hq : 0 ≤ (q:ℚ) := by positivity
  have hr : 0 ≤ (r:ℚ) := by positivity
  have hden : 0 < 1-A := by linarith
  constructor
  · apply (le_div_iff₀ hA).mpr
    nlinarith [mul_nonneg hq hB.le, mul_nonneg hr hc]
  · apply (le_div_iff₀ hden).mpr
    have hrel : (1-A) ≤ 2*C := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hrel hr, mul_nonneg hp hA.le, mul_nonneg hq hB.le]

/-- In the decagon case pi/10 is the angular unit and the corner has size 8. -/
theorem decagon_corner_labels (p q r : ℕ) (h : p+2*q+7*r = 8) (hcap : p+q+r ≤ 2) :
    p = 1 ∧ q = 0 ∧ r = 1 := by omega

/-- The enumeration solves one angular equation with q < r. -/
theorem recover_second_angle (a b c p q r t : ℚ)
    (hs : a+b+c = 1) (hv : p*a+q*b+r*c = t) (hqr : q < r) :
    b = (p*a+r*(1-a)-t)/(r-q) := by
  apply (eq_div_iff (by linarith : r-q ≠ 0)).mpr
  have hc : c = 1-a-b := by linarith
  rw [hc] at hv
  nlinarith

private def seeds (n : ℕ) : List ℚ :=
  let δ := cornerAngle n
  [δ,δ/2,1-δ]

private def totals (n : ℕ) : List ℚ := [cornerAngle n,1,2]

private def atWitness (n : ℕ) (A : ℚ) (p q r : ℕ) (t : ℚ) : List Key :=
  let B := ((p : ℚ)*A+(r : ℚ)*(1-A)-t)/((r : ℚ)-q)
  if 0 < B ∧ 2*B ≤ 1-A then [pack n A B (1-A-B)] else []

def rawKeys (n : ℕ) : List Key :=
  ((seeds n).flatMap fun A =>
    (List.range (⌊2/A⌋₊ + 1)).flatMap fun p =>
      (List.range (⌊4/(1-A)⌋₊ + 1)).flatMap fun r =>
        (List.range r).flatMap fun q => (totals n).flatMap (atWitness n A p q r)).dedup

theorem emit_witness (n : ℕ) (A B C t : ℚ) (p q r : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hBC : B ≤ C) (hs : A+B+C = 1)
    (hseed : A ∈ seeds n) (ht : t ∈ totals n) (ht2 : t ≤ 2)
    (hqr : q < r) (hv : (p:ℚ)*A+(q:ℚ)*B+(r:ℚ)*C=t) :
    pack n A B C ∈ rawKeys n := by
  obtain ⟨hp,hr⟩ := witness_bounds A B C p q r hA hB hBC hs (hv.trans_le ht2)
  have hrec := recover_second_angle A B C (p:ℚ) (q:ℚ) (r:ℚ) t hs hv (by exact_mod_cast hqr)
  have hh : 2*B ≤ 1-A := by linarith
  have he : 1-A-B = C := by linarith
  simp only [rawKeys, List.mem_dedup, List.mem_flatMap]
  refine ⟨A,hseed,p,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp)),
    r,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),q,
    List.mem_range.mpr hqr,t,ht,?_⟩
  simp [atWitness, ← hrec, hB, hh, he]

private theorem multiplicity_lt {vs : List Counts} (f g : Counts → ℕ)
    (hs : (vs.map f).sum = (vs.map g).sum)
    (hd : ∃ v ∈ vs, f v ≠ g v) : ∃ v ∈ vs, f v < g v := by
  by_contra h
  push_neg at h
  obtain ⟨v,hv,hneq⟩ := hd
  have hstrict : g v < f v := lt_of_le_of_ne (h v hv) (Ne.symm hneq)
  have hsum := List.sum_lt_sum g f h ⟨v,hv,hstrict⟩
  omega

private theorem weight_expand (k : Key) (v : Counts) :
    (v.p:ℚ)*k.qa+(v.q:ℚ)*k.qb+(v.r:ℚ)*k.qc = v.weight k := by
  simp only [Key.qa, Key.qb, Key.qc, Counts.weight, Nat.cast_add, Nat.cast_mul]
  ring

private theorem pos_seed_mem {x δ : ℚ} {n : ℕ} (hδ : δ = cornerAngle n)
    (h : x=δ ∨ 2*x=δ ∨ 1-x=δ) : x ∈ seeds n := by
  subst δ
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- The original angle counts actually supply one of the bounded search
    witnesses. Reordering the three angle labels changes the associated
    multiplicities in the same way. -/
theorem raw_complete_with (k : Key) (hn : 0 < k.sides) (law : Counts → Prop)
    (hk : VertexConditionsWith k law) :
    k ∈ rawKeys k.sides := by
  obtain ⟨ha,hab,hbc,hsum,hcode,cs,os,hlen,hcorn,hother,hbal,hab',hbc',hca'⟩ := hk
  have hd : 0 < k.denominator := by omega
  have hdq : 0 < (k.denominator : ℚ) := by exact_mod_cast hd
  have hA : 0 < k.qa := div_pos (by exact_mod_cast ha) hdq
  have hAB : k.qa ≤ k.qb := div_le_div_of_nonneg_right (by exact_mod_cast hab) hdq.le
  have hBC : k.qb ≤ k.qc := div_le_div_of_nonneg_right (by exact_mod_cast hbc) hdq.le
  have hB : 0 < k.qb := hA.trans_le hAB
  have hC : 0 < k.qc := hB.trans_le hBC
  have hsumq : k.qa+k.qb+k.qc = 1 := by
    unfold Key.qa Key.qb Key.qc
    field_simp [ne_of_gt hdq]
    exact_mod_cast hsum
  obtain ⟨corner,hmem⟩ : ∃ v, v ∈ cs := by
    cases cs with
    | nil => simp at hlen; omega
    | cons x xs => exact ⟨x, by simp⟩
  obtain ⟨hlo,hhi,hs,_⟩ := hcorn corner hmem
  have hfixed := corner_seed k.qa k.qb k.qc (cornerAngle k.sides)
    corner.p corner.q corner.r hlo hhi hsumq ((weight_expand _ _).trans hs)
  have hnq : 0 < (k.sides:ℚ) := by exact_mod_cast hn
  have hδ : cornerAngle k.sides ≤ 2 := by
    unfold cornerAngle
    have : 0 ≤ 2/(k.sides:ℚ) := by positivity
    linarith
  have vertex (v : Counts) (hv : v ∈ cs ++ os) :
      v.weight k ∈ totals k.sides ∧ v.weight k ≤ 2 := by
    rcases List.mem_append.mp hv with h|h
    · rw [(hcorn v h).2.2.1]; exact ⟨by simp [totals],hδ⟩
    · rcases hother v h with h|h <;> rw [h] <;> exact ⟨by simp [totals],by norm_num⟩
  rcases hfixed with h|h|h
  · obtain ⟨v,hv,hlt⟩ := multiplicity_lt Counts.q Counts.r hbal.2 hbc'
    obtain ⟨ht,ht2⟩ := vertex v hv
    have e := emit_witness k.sides k.qa k.qb k.qc (v.weight k) v.p v.q v.r
      hA hB hBC hsumq (pos_seed_mem rfl h) ht ht2 hlt (weight_expand _ _)
    simpa only [hcode] using e
  · obtain ⟨v,hv,hlt⟩ := multiplicity_lt Counts.p Counts.r (hbal.1.trans hbal.2)
      (by obtain ⟨x,hx,hne⟩ := hca'; exact ⟨x,hx,hne.symm⟩)
    obtain ⟨ht,ht2⟩ := vertex v hv
    have e := emit_witness k.sides k.qb k.qa k.qc (v.weight k) v.q v.p v.r
      hB hA (hAB.trans hBC) (by linarith) (pos_seed_mem rfl h) ht ht2 hlt
      (by linarith [weight_expand k v])
    simpa only [pack_swap k.sides k.qa k.qb k.qc,hcode] using e
  · obtain ⟨v,hv,hlt⟩ := multiplicity_lt Counts.p Counts.q hbal.1 hab'
    obtain ⟨ht,ht2⟩ := vertex v hv
    have e := emit_witness k.sides k.qc k.qa k.qb (v.weight k) v.r v.p v.q
      hC hA hAB (by linarith) (pos_seed_mem rfl h) ht ht2 hlt
      (by linarith [weight_expand k v])
    simpa only [pack_cycle k.sides k.qa k.qb k.qc,hcode] using e

theorem raw_complete (k : Key) (hn : 0 < k.sides) (hk : AngleConditions k) :
    k ∈ rawKeys k.sides :=
  raw_complete_with k hn (GaloisCorner k) hk

def profiles (pMax qMax rMax : ℕ) : List Counts :=
  (List.range (pMax+1)).flatMap fun p => (List.range (qMax+1)).flatMap fun q =>
    (List.range (rMax+1)).map fun r => ⟨p,q,r⟩

theorem in_profiles (v : Counts) (a b c : ℕ)
    (hp : v.p ≤ a) (hq : v.q ≤ b) (hr : v.r ≤ c) : v ∈ profiles a b c := by
  simp only [profiles,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨v.p, by omega, v.q, by omega, v.r, by omega, by cases v; rfl⟩

private instance (k : Key) (v : Counts) : Decidable (GaloisCorner k v) := by
  unfold GaloisCorner
  infer_instance

private def allowedCorners (k : Key) : List Counts := (profiles 2 2 2).filter fun v =>
  decide (1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧
    v.weight k = cornerAngle k.sides ∧ GaloisCorner k v)

private def otherProfiles (k : Key) : List Counts :=
  (profiles (2*k.denominator/k.a) (2*k.denominator/k.b) (2*k.denominator/k.c)).filter
    fun v => decide (v.weight k = 1 ∨ v.weight k = 2)

private def directions : List (ℤ × ℤ) := [(1,2),(1,0),(3,1),(-4,3),(-1,0),(1,-3)]

private def score (dir : ℤ × ℤ) (v : Counts) : ℤ :=
  dir.1*((v.p:ℤ)-v.r) + dir.2*((v.q:ℤ)-v.r)

private def separates (d : ℤ × ℤ) (cs os : List Counts) : Bool :=
  cs.all (fun v => decide (0 < score d v)) && os.all (fun v => decide (0 ≤ score d v))

private def localTests (k : Key) : Bool :=
  let cs := allowedCorners k
  !cs.isEmpty && !(directions.any (fun d => separates d cs (otherProfiles k)))

private theorem profile_of_corner (k : Key) (v : Counts) (h :
    1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧ v.weight k = cornerAngle k.sides ∧ GaloisCorner k v) :
    v ∈ allowedCorners k := by
  have hbound := h.2.1
  apply List.mem_filter.mpr
  exact ⟨in_profiles v 2 2 2 (by omega) (by omega) (by omega),decide_eq_true h⟩

private theorem profile_of_other (k : Key) (v : Counts)
    (hpos : 0 < k.a) (hab : k.a ≤ k.b) (hbc : k.b ≤ k.c) (hd : 0 < k.denominator)
    (h : v.weight k = 1 ∨ v.weight k = 2) : v ∈ otherProfiles k := by
  have hmax : v.weight k ≤ 2 := by rcases h with h|h <;> rw [h] <;> norm_num
  unfold Counts.weight at hmax
  have hdq : 0 < (k.denominator : ℚ) := by exact_mod_cast hd
  have H : v.p*k.a+v.q*k.b+v.r*k.c ≤ 2*k.denominator := by
    exact_mod_cast (div_le_iff₀ hdq).mp hmax
  apply List.mem_filter.mpr
  refine ⟨in_profiles _ _ _ _ ?_ ?_ ?_,decide_eq_true h⟩
  all_goals apply (Nat.le_div_iff_mul_le (by omega)).mpr; omega

private theorem sum_score (d : ℤ × ℤ) (vs : List Counts) :
    (vs.map (score d)).sum =
    d.1*(((vs.map Counts.p).sum : ℤ)-(vs.map Counts.r).sum) +
    d.2*(((vs.map Counts.q).sum : ℤ)-(vs.map Counts.r).sum) := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,score]; ring

theorem localTests_complete (k : Key) (hn : 0 < k.sides) (hk : AngleConditions k) :
    localTests k = true := by
  obtain ⟨ha,hab,hbc,hs,_,cs,os,hlen,hcorn,hother,hbal,_⟩ := hk
  have hd : 0 < k.denominator := by omega
  obtain ⟨x,hx⟩ : ∃ v, v ∈ cs := by
    cases cs with
    | nil => simp at hlen; omega
    | cons x xs => exact ⟨x,by simp⟩
  have hxc := profile_of_corner k x (hcorn x hx)
  have hc : (allowedCorners k).isEmpty = false := by
    cases e : allowedCorners k with
    | nil => simp [e] at hxc
    | cons => rfl
  have none : directions.any (fun d => separates d (allowedCorners k) (otherProfiles k)) = false := by
    by_contra h
    have hot : directions.any (fun d => separates d (allowedCorners k) (otherProfiles k)) = true := by
      cases e : directions.any (fun d => separates d (allowedCorners k) (otherProfiles k)) <;> simp_all
    obtain ⟨d,_,hs⟩ := List.any_eq_true.mp hot
    obtain ⟨sc,so⟩ := Bool.and_eq_true_iff.mp hs
    have pos (v : Counts) (hv : v ∈ cs) : 0 < score d v :=
      of_decide_eq_true (List.all_eq_true.mp sc _ (profile_of_corner _ _ (hcorn _ hv)))
    have nonneg (v : Counts) (hv : v ∈ cs ++ os) : 0 ≤ score d v := by
      rcases List.mem_append.mp hv with hv|hv
      · exact (pos _ hv).le
      · exact of_decide_eq_true (List.all_eq_true.mp so _
          (profile_of_other _ _ ha hab hbc hd (hother _ hv)))
    have strict := List.sum_lt_sum (fun _ : Counts => (0:ℤ)) (score d) nonneg
      ⟨x,List.mem_append.mpr (Or.inl hx),pos x hx⟩
    have hz : ((cs ++ os).map (score d)).sum = 0 := by
      rw [sum_score,hbal.1,hbal.2]; ring
    rw [hz] at strict
    simpa using strict
  simp [localTests,hc,none]

def CanonicalQ (k : Key) : Prop :=
  let n : ℚ := k.sides
  let h := 1/2-1/n
  k.rationals.Perm [h,h,2/n] ∨ k.rationals.Perm [h,1/n,1/2]

private instance (k : Key) : Decidable (CanonicalQ k) := by unfold CanonicalQ; infer_instance
private instance (k : Key) : Decidable (TipShape k) := by unfold TipShape; infer_instance

private def extra (k : Key) : Bool := decide (¬ CanonicalQ k ∧ ¬ TipShape k)

/-- Surviving candidates for one prescribed polygon order. -/
def searchOrder (n : ℕ) : List Key :=
  (rawKeys n).filter (fun k => extra k && localTests k)

def searchOutput : List Key := finiteOrders.flatMap searchOrder

/-- Compare one exhaustive search with the certificate keys of the same order.
Each closed check has an independent proof term. -/
private def OrderMatches (n : ℕ) : Prop :=
  (searchOrder n).toFinset =
    ((records.map Record.key).filter (fun k => decide (k.sides = n))).toFinset

private instance (n : ℕ) : Decidable (OrderMatches n) := by
  unfold OrderMatches
  infer_instance

section
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem matches_5 : OrderMatches 5 := by decide +kernel
private theorem matches_7 : OrderMatches 7 := by decide +kernel
private theorem matches_8 : OrderMatches 8 := by decide +kernel
private theorem matches_9 : OrderMatches 9 := by decide +kernel
private theorem matches_10 : OrderMatches 10 := by decide +kernel
private theorem matches_11 : OrderMatches 11 := by decide +kernel
private theorem matches_12 : OrderMatches 12 := by decide +kernel
private theorem matches_13 : OrderMatches 13 := by decide +kernel
private theorem matches_14 : OrderMatches 14 := by decide +kernel
private theorem matches_15 : OrderMatches 15 := by decide +kernel
private theorem matches_16 : OrderMatches 16 := by decide +kernel
private theorem matches_17 : OrderMatches 17 := by decide +kernel
private theorem matches_18 : OrderMatches 18 := by decide +kernel
private theorem matches_19 : OrderMatches 19 := by decide +kernel
private theorem matches_20 : OrderMatches 20 := by decide +kernel
private theorem matches_21 : OrderMatches 21 := by decide +kernel
private theorem matches_22 : OrderMatches 22 := by decide +kernel
private theorem matches_23 : OrderMatches 23 := by decide +kernel
private theorem matches_24 : OrderMatches 24 := by decide +kernel
private theorem matches_30 : OrderMatches 30 := by decide +kernel
private theorem matches_42 : OrderMatches 42 := by decide +kernel
end

private theorem orderMatches (n : ℕ) (hn : n ∈ finiteOrders) : OrderMatches n := by
  simp only [finiteOrders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact matches_5
  · exact matches_7
  · exact matches_8
  · exact matches_9
  · exact matches_10
  · exact matches_11
  · exact matches_12
  · exact matches_13
  · exact matches_14
  · exact matches_15
  · exact matches_16
  · exact matches_17
  · exact matches_18
  · exact matches_19
  · exact matches_20
  · exact matches_21
  · exact matches_22
  · exact matches_23
  · exact matches_24
  · exact matches_30
  · exact matches_42

/-- The registered finite list is exactly the output of the angle necessary
conditions and six separation tests. Geometric attainability is a separate question. -/
theorem finite_output :
    (searchOutput.toFinset = (records.map Record.key).toFinset) ∧
    (records.map Record.key).Nodup ∧ records.length = 17 := by
  refine ⟨?_, by decide, by decide⟩
  ext k
  simp only [List.mem_toFinset, searchOutput, List.mem_flatMap]
  constructor
  · rintro ⟨n, hn, hk⟩
    have he := orderMatches n hn
    unfold OrderMatches at he
    have hm : k ∈ (searchOrder n).toFinset := List.mem_toFinset.mpr hk
    rw [he] at hm
    exact (List.mem_filter.mp (List.mem_toFinset.mp hm)).1
  · intro hk
    have recorded : (records.map Record.key).all (fun e => decide (e.sides ∈ finiteOrders)) = true :=
      by decide
    have hn : k.sides ∈ finiteOrders :=
      of_decide_eq_true (List.all_eq_true.mp recorded k hk)
    refine ⟨k.sides, hn, ?_⟩
    have he := orderMatches k.sides hn
    unfold OrderMatches at he
    apply List.mem_toFinset.mp
    rw [he]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hk, by simp⟩)

theorem enumeration_complete (k : Key) (hn : 0 < k.sides) (horder : k.sides ∈ finiteOrders)
    (h : AngleConditions k) (hnc : ¬ CanonicalQ k) (hnt : ¬ TipShape k) :
    ∃ r ∈ records, r.key = k := by
  have hmem : k ∈ searchOutput := by
    apply List.mem_flatMap.mpr
    refine ⟨k.sides,horder,List.mem_filter.mpr ⟨raw_complete k hn h,?_⟩⟩
    simp [extra,hnc,hnt,localTests_complete k hn h]
  have hfin : k ∈ searchOutput.toFinset := by simpa using hmem
  rw [finite_output.1] at hfin
  apply List.mem_map.mp
  simpa using hfin

end RegularPolygonTiling
