"""Reproduce the cap-free incidence search using exact integers.

Solve the two independent vertex equations by Cramer's rule, constrain the
conjugate area signs, then check ordinary angles and a global balance. The
catalogues compared at the end are read directly from the Lean sources.
"""
from math import gcd, lcm
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[1] / "RegularPolygonTiling"
ORDERS = (5, *range(7, 25), 30, 42)


def key(n, a, b, c, d):
    factor = gcd(d, gcd(a, b))
    return (n, a // factor, b // factor, c // factor, d // factor)


def candidates(n):
    answers = set()
    targets = (n - 2, n, 2 * n)

    def solve(p, q, r, P, Q, R, T, U):
        # Equations are (p-r)a + (q-r)b = T/n - r and its counterpart.
        x, y, z = p - r, q - r, T - n * r
        X, Y, Z = P - R, Q - R, U - n * R
        denominator = n * (x * Y - y * X)
        if denominator == 0:
            return
        a, b = z * Y - y * Z, x * Z - z * X
        if denominator < 0:
            a, b, denominator = -a, -b, -denominator
        c = denominator - a - b
        if 0 < a <= b <= c:
            answers.add(key(n, a, b, c, denominator))

    # Equal second and third coefficients force the first angle.
    for r in range(1, 7):
        for p in range(r):
            for T in targets:
                if n * r <= T:
                    continue
                p_limit = 2 * n * (r - p) // (n * r - T)
                for R in range(1, 7):
                    for Q in range(R):
                        for P in range(p_limit + 1):
                            for U in targets:
                                solve(p, r, r, P, Q, R, T, U)

    # Negative determinant gives a strict upper bound for p*H+P*h.
    for r in range(1, 7):
        for q in range(r):
            h = r - q
            for R in range(7):
                for Q in range(R + 1, 2 * max(n, 6) + 1):
                    H = Q - R
                    budget = r * H + R * h - 1
                    for T in targets:
                        for U in targets:
                            # Skip pairs whose Cramer numerator would give a≤0.
                            if (n * r - T) * H <= (U - n * R) * h:
                                continue
                            for p in range(budget // H + 1):
                                for P in range((budget - p * H) // h + 1):
                                    solve(p, q, r, P, Q, R, T, U)
    return answers


def passes_sign(k):
    n, a, b, c, d = k
    period = lcm(n, 2 * d)
    for j in range(1, period):
        if gcd(j, period) != 1 or 2 * (j % n) >= n:
            continue
        # On this half of the units sin(2πj/n)>0. Since a+b+c=d,
        # the sine product has positive sign precisely for residue sum d.
        if (j * a % d) + (j * b % d) + (j * c % d) != d:
            return False
    return True


def scores(k, target):
    n, a, b, c, d = k
    total, remainder = divmod(d * target, n)
    if remainder:
        return
    for r in range(total // c + 1):
        for q in range((total - r * c) // b + 1):
            p, remainder = divmod(total - r * c - q * b, a)
            if not remainder:
                yield -4 * p + 3 * q + r


def passes_balance(k):
    n = k[0]
    corners = list(scores(k, n - 2))
    if not corners:
        return False
    return min(corners) <= 0 or any(
        s < 0 for target in (n, 2 * n) for s in scores(k, target)
    )


def read_catalogue(name, pattern):
    return {
        tuple(int(x) for x in match.split(","))
        for match in re.findall(pattern, (SOURCE / name).read_text(), re.MULTILINE)
    }


def standard(n):
    shapes = ((n - 2, n - 2, 4), (n - 2, 2, n), (2, 2, 2 * n - 4))
    return {key(n, *sorted(angles), 2 * n) for angles in shapes}


def main():
    old = read_catalogue("Data.lean", r"^  ⟨⟨([\d, ]+)⟩,")
    extra = read_catalogue("ExtraAreaData.lean", r"^  ⟨([\d, ]+)⟩")
    if len(old) != 17 or len(extra) != 7:
        raise AssertionError((old, extra))
    expected = old | extra | set().union(*(standard(n) for n in ORDERS))
    survivors = set()
    raw = signed = 0
    for n in ORDERS:
        seeds = candidates(n)
        sign = {k for k in seeds if passes_sign(k)}
        accepted = {k for k in sign if passes_balance(k)}
        raw += len(seeds)
        signed += len(sign)
        survivors.update(accepted)
        print(f"n={n:2}: {len(seeds):3} keys, {len(sign)} pass sign, {len(accepted)} pass balance")
    if (raw, signed, len(survivors)) != (4289, 92, 87) or survivors != expected:
        raise AssertionError((raw, signed, len(survivors), sorted(survivors ^ expected)))
    print("4,289 keys, 92 pass the sign, 87 survive. All 63 standard or tip keys,")
    print("17 original exceptional keys and seven extra area keys match the Lean data.")


if __name__ == "__main__":
    main()
