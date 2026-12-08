"""Verify the finite part of the regular-polygon triangular tiling classification.

Run with Python 3.10+ and SymPy. All computations use integers and rationals.
The proof note states the external geometric theorems and explains the last
decagon corner contradiction.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

import sympy as sp


X = sp.Symbol("x")
SIDE_COUNTS = [5, *range(7, 25), 30, 42]


def unit_fractions(numerators, denominator):
    return tuple(Fraction(i, denominator) for i in numerators)


def candidate_shapes(n):
    """At a corner, one or two tile angles sum to delta (units of pi)."""
    delta = Fraction(n - 2, n)
    fixed_angles = (delta, delta / 2, 1 - delta)
    candidates = set()
    for alpha in fixed_angles:
        # Some vertex has q < r for the remaining angles beta <= gamma.
        for p in range(int(2 / alpha) + 1):
            for r in range(1, int(4 / (1 - alpha)) + 1):
                for q in range(r):
                    for vertex_angle in (delta, 1, 2):
                        beta = (p * alpha + r * (1 - alpha) - vertex_angle) / (r - q)
                        if 0 < beta <= (1 - alpha) / 2:
                            candidates.add(tuple(sorted((alpha, beta, 1 - alpha - beta))))
    return candidates


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def in_positive_cone(target, vectors):
    """A vector in a planar cone is a nonnegative sum of at most two generators."""
    if target == (0, 0):
        return True
    for v in vectors:
        if det(v, target) == 0 and sum(x*y for x, y in zip(v, target)) > 0:
            return True
    for a, b in combinations(vectors, 2):
        determinant = det(a, b)
        if determinant * det(target, b) > 0 and determinant * det(a, target) > 0:
            return True
    return False


def possible_angle_counts(n, angles):
    """Check the Galois condition (K) and a relaxation of angle-count balance."""
    d = lcm(n, *(f.denominator for f in angles))
    a, b, c = (int(f * d) for f in angles)
    conjugates = [(k*a % d, k*b % d, k*c % d, k % n)
                  for k in range(1, d) if gcd(k, d) == 1 and 2*(k % n) < n]
    if any(aa + bb + cc != d for aa, bb, cc, _ in conjugates):
        return False
    corner_differences = set()
    for p, q, r in product(range(3), repeat=3):
        if not 1 <= p + q + r <= 2:
            continue
        if all(n*(p*aa + q*bb + r*cc) == d*(n - 2*k)
               for aa, bb, cc, k in conjugates):
            corner_differences.add((r-p, r-q))
    if not corner_differences:
        return False

    interior_differences = set()
    for total in (d, 2*d):
        for p in range(total // a + 1):
            for q in range((total - p*a) // b + 1):
                remaining = total - p*a - q*b
                if remaining % c == 0:
                    r = remaining // c
                    interior_differences.add((p-r, q-r))
    sums = {(0, 0)}
    for _ in range(n):
        sums = {(i + s, j + t) for i, j in sums for s, t in corner_differences}
    return any(in_positive_cone(target, interior_differences) for target in sums)


@lru_cache(None)
def real_cyclotomic_polynomial(d):
    """Minimal polynomial of x = z + z^{-1} for a primitive dth root z."""
    z = sp.Symbol("z")
    resultant = sp.resultant(sp.cyclotomic_poly(d, z), z**2 - X*z + 1, z)
    return sp.Poly(resultant, X).sqf_part().monic().as_expr()


def area_matrix(n, angles):
    """Nonconstant coefficients of the six possible products in m = C L^2."""
    d = lcm(n, *(2*f.denominator for f in angles))
    idx = [int(d*f/2) for f in angles]
    modulus = real_cyclotomic_polynomial(d)

    def reduced(value):
        return sp.rem(value, modulus, X)

    def sine_ratio(j):
        return reduced(sp.chebyshevu(j - 1, X/2))

    sides = [sine_ratio(j) for j in idx]
    polygon_cosine = reduced(sp.chebyshevt(d//n, X/2))
    denominator = reduced(2*(1-X**2/4)*sine_ratio(d//n)*sp.prod(sides))
    coefficient = reduced(n*(1+polygon_cosine)*sp.invert(denominator, modulus, X))
    polynomials = [sp.Poly(reduced(coefficient*s*t), X)
                   for s, t in combinations_with_replacement(sides, 2)]
    return sp.Matrix([[p.nth(i) for p in polynomials]
                      for i in range(1, sp.degree(modulus, X))])


def permits_nonnegative_monomials(matrix):
    """Does Mz=0 have a nonzero z>=0? Normalize by sum(z)=1.

    A feasible solution of minimum support gives independent augmented
    columns, so testing every independent support is exact and exhaustive.
    """
    system = matrix.col_join(sp.ones(1, 6))
    target = sp.zeros(system.rows, 1)
    target[-1] = 1
    for size in range(1, 7):
        for support in combinations(range(6), size):
            reduced, pivots = system[:, support].row_join(target).rref()
            if pivots == tuple(range(size)) and all(reduced[i, -1] >= 0 for i in range(size)):
                return True
    return False


def row_is_forced(matrix, row):
    return matrix.rank() == matrix.col_join(sp.Matrix([row])).rank()


def check_exceptional_forms(n, angles, matrix):
    """Verify the exact identities used in the four final hand arguments.

    Coordinates in the rows are u², 2uv, 2uw, v², 2vw, w².
    """
    relations = {
        (5, unit_fractions((1, 9, 20), 30)): [
            (0, 0, 0, 1, 0, 1), (19, -38, 0, 46, 0, 27)],
        (5, unit_fractions((1, 6, 13), 20)): [
            (0, 0, 0, 1, 0, 1), (-19, 0, 19, -8, 0, 11)],
        (5, unit_fractions((1, 3, 6), 10)): [
            (0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 1, 0), (-1, 1, 0, 4, 0, 5)],
        (10, unit_fractions((1, 2, 7), 10)): [
            (0, 0, 1, 1, 0, 3)],
    }
    key = (n, angles)
    if key not in relations or not all(row_is_forced(matrix, row) for row in relations[key]):
        raise AssertionError(f"Unresolved case: {key}")


def main():
    count = 0
    leftovers = []
    for n in SIDE_COUNTS:
        half_corner = Fraction(n-2, 2*n)
        known = {tuple(sorted(shape)) for shape in (
            (half_corner, half_corner, Fraction(2, n)),
            (half_corner, Fraction(1, 2), Fraction(1, n)),
            unit_fractions((1, 1, n-2), n),  # excluded by published Lemma 3.5
        )}
        extra = [f for f in sorted(candidate_shapes(n) - known) if possible_angle_counts(n, f)]
        for angles in extra:
            count += 1
            matrix = area_matrix(n, angles)
            if permits_nonnegative_monomials(matrix):
                check_exceptional_forms(n, angles, matrix)
                leftovers.append((n, angles))
        print(f"N={n:2}   extra shapes after angle tests: {len(extra)}", flush=True)
    print(f"Extra shapes tested: {count}. Cases needing the final hand arguments: {len(leftovers)}.")
    for n, angles in leftovers:
        print(n, " ".join(map(str, angles)))


if __name__ == "__main__":
    main()
