"""Replay the six separating directions used by AngleSearch.lean on exact integers.

The main checker uses a planar cone feasibility test. This companion tests
the simpler obstruction used by the Lean draft and compares the full output
with the data it feeds to the area certificates.
"""
import re
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from pathlib import Path

from regular_polygon_checker import SIDE_COUNTS, candidate_shapes, unit_fractions

DIRECTIONS = ((1, 2), (1, 0), (3, 1), (-4, 3), (-1, 0), (1, -3))


def state_difference(v, w):
    p, q, r = v
    return w[0]*(p-r) + w[1]*(q-r)


def profiles(n, f):
    den = lcm(*(x.denominator for x in f))
    a, b, c = (int(x*den) for x in f)
    d = lcm(n, den)
    residues = [
        (k*a*(d//den) % d, k*b*(d//den) % d, k*c*(d//den) % d, k % n)
        for k in range(d) if gcd(k, d) == 1 and 2*(k % n) < n
    ]
    corners = [
        (p, q, r) for p, q, r in product(range(3), repeat=3)
        if 1 <= p+q+r <= 2
        and n*(a*p+b*q+c*r) == (n-2)*den
        and all(aa+bb+cc == d and n*(p*aa+q*bb+r*cc) == d*(n-2*j)
                for aa, bb, cc, j in residues)
    ]
    if not corners:
        return [], []
    others = [(p, q, r)
              for p, q, r in product(range(2*den//a+1), range(2*den//b+1), range(2*den//c+1))
              if a*p+b*q+c*r in (den, 2*den)]
    return corners, others


def area_sign_closure(n, angles):
    """Check ordinary corner profiles against the independent conjugated-area sign."""
    den = lcm(*(x.denominator for x in angles))
    a, b, c = (int(x * den) for x in angles)
    period = lcm(n, 2 * den)

    def sine_sign(index, divisor):
        quotient, remainder = divmod(index, divisor)
        if remainder == 0:
            return 0
        return -1 if quotient % 2 else 1

    for j in range(period):
        if gcd(j, period) == 1:
            sign = sine_sign(2 * j, n)
            for angle in (a, b, c):
                sign *= sine_sign(j * angle, den)
            if sign < 0:
                return False
    ordinary = {
        (p, q, r) for p, q, r in product(range(3), repeat=3)
        if 1 <= p + q + r <= 2 and n*(a*p + b*q + c*r) == (n-2)*den
    }
    full, _ = profiles(n, angles)
    if ordinary != set(full):
        raise AssertionError((n, angles, ordinary, full))
    return True


def main():
    survivors = set()
    after_galois = 0
    raw = signed = 0
    for n in SIDE_COUNTS:
        half = Fraction(n-2, 2*n)
        standard = {
            tuple(sorted(f)) for f in (
                (half, half, Fraction(2,n)), (half, Fraction(1,n), Fraction(1,2)),
                unit_fractions((1, 1, n-2), n))
        }
        candidates = candidate_shapes(n)
        raw += len(candidates)
        signed += sum(area_sign_closure(n, f) for f in candidates)
        for f in candidates - standard:
            corners, others = profiles(n, f)
            if not corners:
                continue
            after_galois += 1
            if any(all(state_difference(v, w) > 0 for v in corners) and
                   all(state_difference(v, w) >= 0 for v in others) for w in DIRECTIONS):
                continue
            den = lcm(*(x.denominator for x in f))
            survivors.add((n, *(int(x*den) for x in f), den))
    file = Path(__file__).resolve().parents[1]/'RegularPolygonTiling'/'Data.lean'
    exported = [tuple(map(int, s.split(',')))
                for s in re.findall(r'^  ⟨⟨([\d, ]+)⟩,', file.read_text(), re.MULTILINE)]
    if after_galois != 24 or len(exported) != 17 or set(exported) != survivors:
        raise AssertionError((after_galois, exported, sorted(survivors)))
    if (raw, signed) != (3001, 87):
        raise AssertionError((raw, signed))
    print("All 3,001 raw keys checked. The 87 passing the area sign recover every two-angle corner equation.")
    print("24 shapes pass the corner and Galois tests; 7 fail the balance directions.")
    print("All 17 remaining normalized angle keys match the Lean area records.")


if __name__ == '__main__':
    main()
