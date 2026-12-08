import RegularPolygonTiling.Geometry
import RegularPolygonTiling.Obstructions

noncomputable section
namespace RegularPolygonTiling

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
  Nat.gcd k.a (Nat.gcd k.b k.c) = 1 ∧
  ∃ (corners others : List Counts),
    corners.length = k.sides ∧
    (∀ v ∈ corners, 1 ≤ v.p+v.q+v.r ∧ v.p+v.q+v.r ≤ 2 ∧
      v.weight k = cornerAngle k.sides ∧ GaloisCorner k v) ∧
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

/-! Explicit interfaces to the parts of the paper still to be ported to
Lean. These hypotheses keep the theorem below conditional. -/

/-- Published regular/irregular and large-order reductions, corner theorem,
    conjugacy condition and elementary angle counting. -/
def GeometricAngleReduction : Prop :=
  ∀ n s, AllowedOrder n → Realizes n s → ¬ Canonical n s →
    ∃ k : Key, k.sides = n ∧ n ∈ finiteOrders ∧ k.angles.Perm s ∧
      AngleConditions k ∧ ¬ TipShape k

/-- All noncanonical candidates with the given angle counts appear in the
    exported table. The Python angle search independently recomputes the list. -/
def EnumerationComplete : Prop :=
  ∀ k : Key, k.sides ∈ finiteOrders → AngleConditions k → ¬ TipShape k →
    ¬ Canonical k.sides k.angles → ∃ r ∈ records, r.key = k

/-- The congruent boundary and area identity supplies annihilation by the
    real-cyclotomic coefficient rows. In the exceptional decagon, the chosen
    polygon side touches a tile with its 18-degree corner, forcing v+w>0. -/
def BoundaryAreaReduction : Prop :=
  ∀ r ∈ records, ∀ s, r.key.angles.Perm s → Realizes r.key.sides s →
    ∃ u v w : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 < u+v+w ∧
      (r.key = decagonKey → 0 < v+w) ∧ (∀ row ∈ r.rows, row.eval u v w = 0)

/-- Realization via the center sectors and their bisected halves. -/
def SectorConstructions : Prop :=
  ∀ n s, AllowedOrder n → Canonical n s → Realizes n s

theorem classification (geom : GeometricAngleReduction) (enumeration : EnumerationComplete)
    (area : BoundaryAreaReduction) (build : SectorConstructions) (n : ℕ) (s : List ℝ)
    (hn : AllowedOrder n) : Realizes n s ↔ Canonical n s := by
  constructor
  · intro ht
    by_contra hc
    obtain ⟨k, hkn, hf, hp, hcond, htip⟩ := geom n s hn ht hc
    have hkc : ¬ Canonical k.sides k.angles := by
      rw [hkn]
      intro h
      rcases h with h | h
      · exact hc (Or.inl (hp.symm.trans h))
      · exact hc (Or.inr (hp.symm.trans h))
    obtain ⟨r, hr, hkey⟩ := enumeration k (by simpa only [hkn] using hf) hcond htip hkc
    have hp' : r.key.angles.Perm s := by simpa only [hkey] using hp
    have ht' : Realizes r.key.sides s := by simpa [hkey,hkn] using ht
    obtain ⟨u,v,w,hu,hv,hw,hne,hlong,hrows⟩ := area r hr s hp' ht'
    exact all_obstructed r hr u v w hu hv hw hne hlong hrows
  · exact build n s hn

end RegularPolygonTiling
