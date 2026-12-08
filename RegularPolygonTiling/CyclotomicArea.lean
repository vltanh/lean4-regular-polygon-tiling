module

public import RegularPolygonTiling.Data

@[expose] public section

/-!
# Boundary rows from the cyclotomic area equation

A rational polynomial vanishing at one primitive root vanishes at its
primitive conjugates. Multiply by a mask vanishing at all the other roots.
Summing over all powers of a primitive root then selects exactly the terms
with exponent divisible by the order. Each row witness supplies a small
integer polynomial to multiply by before taking that sum.
-/

namespace RegularPolygonTiling
namespace Area

/-- A common order for the polygon angle and the three tile angles. -/
def order (k : Key) : ℕ := Nat.lcm k.sides (2 * k.denominator)

def index (k : Key) (p : ℕ) : ℕ := order k * p / (2 * k.denominator)

/-- At the standard primitive root this is twice i times the sine. -/
def sine {R : Type*} [CommRing R] (d j : ℕ) (z : R) : R := z^j - z^(d-j)

/-- The boundary-length and tile-area equation with the sine denominators cleared.
The signs come from (2i)² = -4. The three integers count full sides of each length. -/
def scalar {R : Type*} [CommRing R] (k : Key) (m : ℕ) (u v w : ℤ) (z : R) : R :=
  let d := order k
  let j := d / k.sides
  let x := sine d (index k k.a) z
  let y := sine d (index k k.b) z
  let t := sine d (index k k.c) z
  (m : R) * (sine d j z * x * y * t) +
    (k.sides : R) * (2 + z^j + z^(d-j)) * ((u : R)*x + (v : R)*y + (w : R)*t)^2

/-- A single scalar equality at one primitive root, with an integral number of tiles. -/
def CyclotomicIdentity (k : Key) (u v w : ℤ) : Prop :=
  ∃ (m : ℕ) (z : ℂ), IsPrimitiveRoot z (order k) ∧ scalar k m u v w z = 0

end Area

namespace Area

/-- The scalar has rational coefficients, so its vanishing is independent of the primitive root. -/
theorem scalar_conjugate {k m u v w} {z y : ℂ} (hd : 0 < order k)
    (hz : IsPrimitiveRoot z (order k)) (hy : IsPrimitiveRoot y (order k))
    (h : scalar k m u v w z = 0) : scalar k m u v w y = 0 := by
  let p := scalar k m u v w (Polynomial.X : Polynomial ℚ)
  have he (t : ℂ) : Polynomial.aeval t p = scalar k m u v w t := by
    simp only [p, scalar, sine, map_add, map_sub, map_mul, map_pow, map_natCast,
      map_intCast, map_ofNat, Polynomial.aeval_X]
  have hdiv := minpoly.dvd ℚ z ((he z).trans h)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hz hd,
    Polynomial.cyclotomic_eq_minpoly_rat hy hd] at hdiv
  obtain ⟨q, hq⟩ := hdiv
  rw [← he y, hq, map_mul, minpoly.aeval, zero_mul]

/-- Sparse integer polynomials. Repeated powers are allowed, so multiplication
only needs a Cartesian product. -/
abbrev Sparse := List (ℕ × ℤ)

private def value (z : ℂ) : Sparse → ℂ
  | [] => 0
  | (j,c) :: p => (c : ℂ)*z^j + value z p

def product (p q : Sparse) : Sparse :=
  p.flatMap fun t => q.map fun s => (t.1+s.1,t.2*s.2)

private theorem value_append (z : ℂ) (p q : Sparse) :
    value z (p ++ q) = value z p + value z q := by
  induction p with
  | nil => simp [value]
  | cons t p ih => rcases t with ⟨j,c⟩; simp [value, ih, add_assoc]

private theorem value_product (z : ℂ) (p q : Sparse) :
    value z (product p q) = value z p * value z q := by
  have term (j : ℕ) (c : ℤ) : value z (q.map fun s => (j+s.1,c*s.2)) =
      (c : ℂ)*z^j*value z q := by
    induction q with
    | nil => simp [value]
    | cons t q ih =>
      rcases t with ⟨a,b⟩
      simp only [List.map_cons, value, Int.cast_mul, pow_add, ih]
      ring
  induction p with
  | nil => simp [product, value]
  | cons t p ih =>
    rcases t with ⟨j,c⟩
    rw [show product ((j,c)::p) q =
      q.map (fun s => (j+s.1,c*s.2)) ++ product p q by rfl,
      value_append, term, ih]
    simp only [value]
    ring

/-- Sum of coefficients at multiples of d, including exponent zero. -/
def cyclic (d : ℕ) : Sparse → ℤ
  | [] => 0
  | (j,c) :: p => (if d ∣ j then c else 0) + cyclic d p

private theorem cyclic_trace {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d) (p : Sparse) :
    ∑ i ∈ Finset.range d, value (z^i) p = (d : ℂ) * (cyclic d p : ℂ) := by
  have geom (j : ℕ) : ∑ i ∈ Finset.range d, (z^i)^j =
      if d ∣ j then (d : ℂ) else 0 := by
    have eqp (i : ℕ) : (z^i)^j = (z^j)^i := by rw [← pow_mul, Nat.mul_comm i j, pow_mul]
    simp_rw [eqp]
    by_cases h : d ∣ j
    · simp [(hz.pow_eq_one_iff_dvd j).mpr h, h]
    · rw [ite_eq_right h]
      have hp : (z^j)^d = 1 := by rw [← pow_mul, Nat.mul_comm j d, pow_mul, hz.pow_eq_one, one_pow]
      have hgeom := geom_sum_mul (z^j) d
      rw [hp, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (fun e => h ((hz.pow_eq_one_iff_dvd j).mp e)))
  induction p with
  | nil => simp [value, cyclic]
  | cons t p ih =>
    rcases t with ⟨j,c⟩
    simp only [value, cyclic, Finset.sum_add_distrib, ← Finset.mul_sum, geom, ih, Int.cast_add]
    by_cases h : d ∣ j
    · simp [h]
      ring
    · simp [h]

def binomial (d j : ℕ) : Sparse := [(j,1),(d-j,-1)]

def columns (k : Key) : Fin 7 → Sparse :=
  let d := order k
  let j := d / k.sides
  let x := binomial d (index k k.a)
  let y := binomial d (index k k.b)
  let t := binomial d (index k k.c)
  let a : Sparse := [(0,2*(k.sides : ℤ)),(j,(k.sides : ℤ)),(d-j,(k.sides : ℤ))]
  let b := fun v w => product a (product v w)
  ![product (product (binomial d j) x) (product y t), b x x, b x y, b x t,
    b y y, b y t, b t t]

private def monomials (m : ℕ) (u v w : ℤ) : Fin 7 → ℤ :=
  ![(m : ℤ),u^2,2*u*v,2*u*w,v^2,2*v*w,w^2]

def entries (r : Row) : Fin 7 → ℤ := ![0,r.aa,r.ab,r.ac,r.bb,r.bc,r.cc]

private theorem expand_scalar (k : Key) (m : ℕ) (u v w : ℤ) (z : ℂ) :
    ∑ j : Fin 7, (monomials m u v w j : ℂ) * value z (columns k j) =
      scalar k m u v w z := by
  simp [Fin.sum_univ_succ, monomials, columns, value_product, binomial, value, scalar, sine]
  ring

def mask : List ℕ → Sparse
  | [] => [(0,1)]
  | e::es => product [(0,1),(e,-1)] (mask es)

private theorem mask_zero {d i : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    {e : ℕ} (he : d ∣ i*e) {es : List ℕ} (hmem : e ∈ es) :
    value (z^i) (mask es) = 0 := by
  have hp : (z^i)^e = 1 := by rw [← pow_mul]; exact (hz.pow_eq_one_iff_dvd _).mpr he
  induction es with
  | nil => simp at hmem
  | cons a es ih =>
    rw [mask, value_product]
    rcases List.mem_cons.mp hmem with h|h
    · subst a; simp [value, hp]
    · rw [ih h, mul_zero]

structure RowWitness where
  weight : Sparse
  multiplier : ℤ

structure Table where
  excluded : List ℕ
  witnesses : List RowWitness

def weighed (es : List ℕ) (c : RowWitness) := product c.weight (mask es)

def paired {α β} (p : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => p a b && paired p as bs

private theorem paired_get {α β} {p : α → β → Bool} {xs : List α} {ys : List β}
    (h : paired p xs ys = true) {a : α} (ha : a ∈ xs) : ∃ b, p a b = true := by
  induction xs generalizing ys with
  | nil => simp at ha
  | cons x xs ih =>
    cases ys with
    | nil => simp [paired] at h
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with rfl|ht
      · exact ⟨y,hxy⟩
      · exact ih (ys := ys) hrest ht

def rowOK (k : Key) (es : List ℕ) (r : Row) (c : RowWitness) : Bool :=
  decide (c.multiplier ≠ 0 ∧ ∀ j : Fin 7,
    cyclic (order k) (product (weighed es c) (columns k j)) = c.multiplier * entries r j)

def tableOK (r : Record) (t : Table) : Bool :=
  (decide (0 < order r.key) &&
    ((List.range (order r.key)).all fun i =>
      decide (i.Coprime (order r.key)) || t.excluded.any fun e => decide (order r.key ∣ i*e))) &&
    paired (rowOK r.key t.excluded) r.rows t.witnesses

private def tables : List Table :=
[  ⟨[30, 20, 12],
   [⟨[(1, -1), (3, -20)], 15⟩, ⟨[(0, 19), (2, 20), (6, -28)], 5⟩, ⟨[(1, -3), (3, 20)], 5⟩, ⟨[(0, -13), (2, -10), (6, 21)], 5⟩]⟩,
  ⟨[20, 8],
   [⟨[(1, 43), (3, -44)], 15⟩, ⟨[(0, -19), (2, -20), (4, 18)], 10⟩, ⟨[(1, -82), (3, 71)], 15⟩, ⟨[(0, 18), (2, 25), (4, -11)], 15⟩]⟩,
  ⟨[10, 4],
   [⟨[(1, -1), (3, 1)], 5⟩, ⟨[(0, 1), (2, -2)], 5⟩, ⟨[(1, 2), (3, -3)], 10⟩]⟩,
  ⟨[18, 12],
   [⟨[(1, -1), (3, 1)], 9⟩, ⟨[(0, -4), (2, 13), (8, -14)], 9⟩, ⟨[(1, 32), (3, -33)], 162⟩, ⟨[(0, 1), (2, -3), (8, 3)], 27⟩]⟩,
  ⟨[10, 4],
   [⟨[(3, 1)], 20⟩, ⟨[(0, -1), (2, -3)], 50⟩, ⟨[(1, -1), (3, -1)], 50⟩]⟩,
  ⟨[15, 10, 6],
   [⟨[(0, -3), (1, -2), (2, -7), (3, 6)], 50⟩, ⟨[(1, 1), (2, -2)], 50⟩, ⟨[(0, 1), (2, 2), (3, -2)], 50⟩]⟩,
  ⟨[12, 8],
   [⟨[(1, 14), (5, -19)], 36⟩, ⟨[(0, 2), (2, -3)], 24⟩, ⟨[(1, -4), (5, 5)], 36⟩]⟩,
  ⟨[14, 4],
   [⟨[(1, 6), (3, -1)], 210⟩, ⟨[(0, 1), (2, -2), (4, 2)], 14⟩, ⟨[(1, -3), (3, 2)], 42⟩, ⟨[(0, -1), (2, 2), (4, -3)], 98⟩]⟩,
  ⟨[9, 6],
   [⟨[(4, -1)], 18⟩, ⟨[(1, -1), (4, 1)], 18⟩]⟩,
  ⟨[20, 8],
   [⟨[(1, 3), (3, -4)], 220⟩, ⟨[(0, -14), (2, -10), (4, 78), (6, -65)], 40⟩, ⟨[(1, -6), (3, 19)], 220⟩, ⟨[(0, 12), (4, -34), (6, 35)], 40⟩, ⟨[(0, -2), (4, 4), (6, -5)], 40⟩]⟩,
  ⟨[20, 8],
   [⟨[(1, -7), (3, -2)], 60⟩, ⟨[(0, 51), (2, -95), (4, 83), (6, -35)], 20⟩, ⟨[(1, 23), (3, 4)], 60⟩, ⟨[(0, -46), (2, 80), (4, -68), (6, 35)], 40⟩, ⟨[(0, 6), (2, -10), (4, 8), (6, -5)], 40⟩]⟩,
  ⟨[24, 16],
   [⟨[(1, -1), (9, 2)], 72⟩, ⟨[(0, 40), (2, -66), (4, 27)], 144⟩, ⟨[(1, -3), (9, 1)], 24⟩, ⟨[(0, -34), (2, 56), (4, -23)], 48⟩]⟩,
  ⟨[24, 16],
   [⟨[(1, 7), (3, -3)], 216⟩, ⟨[(0, 6), (2, -28), (4, 16), (10, 7)], 24⟩, ⟨[(1, 5), (3, -24)], 216⟩, ⟨[(0, -2), (2, 28), (4, -15), (10, -12)], 48⟩, ⟨[(2, -2), (4, 1), (10, 1)], 24⟩]⟩,
  ⟨[30, 20, 12],
   [⟨[(1, 1)], 60⟩, ⟨[(0, -8), (2, -1), (4, 42), (6, -30)], 30⟩, ⟨[(1, -1), (3, -1)], 30⟩, ⟨[(0, 6), (4, -26), (6, 19)], 30⟩, ⟨[(0, -1), (4, 4), (6, -3)], 30⟩]⟩,
  ⟨[15, 10, 6],
   [⟨[(0, -2), (1, 1), (2, -31), (3, 19)], 30⟩, ⟨[(0, -3), (1, -1), (2, -9), (3, 1)], 30⟩, ⟨[(0, 1), (1, -3), (2, 8), (3, -7)], 90⟩]⟩,
  ⟨[21, 14, 6],
   [⟨[(0, -3), (2, 7), (3, 6), (4, -13), (5, 17)], 84⟩, ⟨[(0, 13), (3, -5), (4, 26), (5, 1)], 42⟩, ⟨[(0, -5), (2, -21), (3, 10), (4, 11), (5, -9)], 84⟩, ⟨[(0, -4), (3, 1), (4, -8), (5, -3)], 42⟩]⟩,
  ⟨[21, 14, 6],
   [⟨[(0, 29), (2, 37), (3, -73), (4, 63), (5, -16)], 42⟩, ⟨[(0, -2), (2, 3), (3, -29), (4, 42), (5, -10)], 42⟩, ⟨[(0, -19), (2, -31), (3, 78), (4, -70), (5, 24)], 42⟩, ⟨[(0, -1), (2, -2), (3, 10), (4, -14), (5, 2)], 42⟩]⟩
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem all_tables : paired tableOK records tables = true := by decide

/-- A checked Fourier certificate sends each row to zero for every integer
solution of the cyclotomic boundary-area equation. -/
theorem rows_of_checked_table (r : Record) (t : Table) (ht : tableOK r t = true)
    (u v w : ℤ) (hi : CyclotomicIdentity r.key u v w) : ∀ row ∈ r.rows, row.eval u v w = 0 := by
  obtain ⟨hbase,hrows⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hpos,hcover⟩ := Bool.and_eq_true_iff.mp hbase
  have hd : 0 < order r.key := of_decide_eq_true hpos
  obtain ⟨m,z,hz,hscalar⟩ := hi
  intro row hrow
  obtain ⟨c,hc⟩ := paired_get hrows hrow
  obtain ⟨hcm,hcoeff⟩ := of_decide_eq_true hc
  let d := order r.key
  let weight := weighed t.excluded c
  let q := monomials m u v w
  let p := columns r.key
  have pointwise (i : ℕ) (h : i < d) :
      value (z^i) weight * (∑ j : Fin 7, (q j : ℂ) * value (z^i) (p j)) = 0 := by
    rw [show (∑ j : Fin 7, (q j : ℂ) * value (z^i) (p j)) = scalar r.key m u v w (z^i) from
      expand_scalar r.key m u v w (z^i)]
    have hh := List.all_eq_true.mp hcover i (List.mem_range.mpr h)
    rcases Bool.or_eq_true_iff.mp hh with hop|hbad
    · rw [scalar_conjugate hd hz (hz.pow_of_coprime i (of_decide_eq_true hop)) hscalar, mul_zero]
    · obtain ⟨e,he,hep⟩ := List.any_eq_true.mp hbad
      change value (z^i) (product c.weight (mask t.excluded)) * _ = 0
      rw [value_product, mask_zero hz (of_decide_eq_true hep) he, mul_zero, zero_mul]
  have tracej (j : Fin 7) :
      (d : ℂ) * ((c.multiplier * entries row j : ℤ) : ℂ) =
        ∑ i ∈ Finset.range d, value (z^i) weight * value (z^i) (p j) := by
    rw [← hcoeff j, ← cyclic_trace hz]
    apply Finset.sum_congr rfl
    intro i _
    exact value_product (z^i) weight (p j)
  have hsum : (d : ℂ) * (c.multiplier : ℂ) * (row.eval u v w : ℂ) = 0 := calc
    _ = ∑ j : Fin 7, (q j : ℂ) * ((d : ℂ) * ((c.multiplier * entries row j : ℤ) : ℂ)) := by
      simp [q, Fin.sum_univ_succ, entries, monomials, Row.eval]
      ring
    _ = ∑ i ∈ Finset.range d, value (z^i) weight * (∑ j : Fin 7, (q j : ℂ) * value (z^i) (p j)) := by
      simp_rw [tracej, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := Finset.sum_eq_zero (fun i hi => pointwise i (Finset.mem_range.mp hi))
  have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcn : (c.multiplier : ℂ) ≠ 0 := by exact_mod_cast hcm
  exact_mod_cast (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero hdn hcn)

/-- All rows, including the three pentagons and the exceptional decagon, follow
from the single area equation at any one primitive root. -/
theorem rows_of_identity (r : Record) (hr : r ∈ records) (u v w : ℤ)
    (hi : CyclotomicIdentity r.key u v w) : ∀ row ∈ r.rows, row.eval u v w = 0 := by
  obtain ⟨t,ht⟩ := paired_get all_tables hr
  exact rows_of_checked_table r t ht u v w hi

end Area
end RegularPolygonTiling
