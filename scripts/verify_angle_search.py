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


def main():
    survivors = set()
    after_galois = 0
    for n in SIDE_COUNTS:
        half = Fraction(n-2, 2*n)
        standard = {
            tuple(sorted(f)) for f in (
                (half, half, Fraction(2,n)), (half, Fraction(1,n), Fraction(1,2)),
                unit_fractions((1, 1, n-2), n))
        }
        for f in candidate_shapes(n) - standard:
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
    print("24 shapes pass the corner and Galois tests; 7 fail the balance directions.")
    print("All 17 remaining normalized angle keys match the Lean area records.")


if __name__ == '__main__':
    main()
