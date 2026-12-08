"""Replay the integer Fourier weights in the finite polygon area certificates, without dependencies."""

from itertools import combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path
import re
import sys


def multiply(left, right):
    return [(i + j, a * b) for (i, a), (j, b) in product(left, right)]


def product_of(*factors):
    value = [(0, 1)]
    for factor in factors:
        value = multiply(value, factor)
    return value


def integers(source):
    return [int(v) for v in source.split(",") if v.strip()]


def read_records(source):
    cases = re.findall(r"⟨⟨([\d, ]+)⟩,\s*\[(.*?)\],\s*\[⟨", source, re.S)
    return [(integers(key), [integers(x) for x in re.findall(r"⟨([\d, -]+)⟩", rows)])
            for key, rows in cases]


def read_tables(source):
    source = source.split("private def tables : List Table :=", 1)[1].split("set_option", 1)[0]
    tables = []
    for parts in re.split(r"⟨\[([\d, ]+)\],\s*\n\s*\[", source)[1::2]:
        tables.append(integers(parts))
    rows = []
    for parts in re.split(r"⟨\[([\d, ]+)\],\s*\n\s*\[", source)[2::2]:
        witnesses = []
        for shifts, multiplier in re.findall(r"⟨\[([^\]]+)\], (\d+)⟩", parts):
            weights = [(int(i), int(c)) for i, c in re.findall(r"\((\d+), (-?\d+)\)", shifts)]
            witnesses.append((weights, int(multiplier)))
        rows.append(witnesses)
    return list(zip(tables, rows, strict=True))


def verify(key, rows, excluded, witnesses):
    n, a, b, c, denominator = key
    d = lcm(n, 2 * denominator)
    for i in range(d):
        assert gcd(i, d) == 1 or any((i * e) % d == 0 for e in excluded), (key, i)
    mask = product_of(*([ (0, 1), (e, -1)] for e in excluded))
    j = d // n

    def sine(i):
        return [(i, 1), (d - i, -1)]

    sides = [sine(d * p // (2 * denominator)) for p in (a, b, c)]
    amplitude = [(0, 2 * n), (j, n), (d - j, n)]
    columns = [product_of(sine(j), *sides)]
    columns.extend(product_of(amplitude, x, y) for x, y in combinations_with_replacement(sides, 2))
    for row, (weight, multiplier) in zip(rows, witnesses, strict=True):
        assert multiplier != 0
        for column, target in zip(columns, [0, *row], strict=True):
            weighted = product_of(weight, mask, column)
            assert sum(c for e, c in weighted if e % d == 0) == multiplier * target, (key, row)
    return len(rows)


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    folder = root / "RegularPolygonTiling"
    records = read_records((folder / "Data.lean").read_text())
    tables = read_tables((folder / "CyclotomicArea.lean").read_text())
    assert len(records) == len(tables) == 17
    count = sum(verify(key, rows, excluded, witnesses)
                for (key, rows), (excluded, witnesses) in zip(records, tables, strict=True))
    assert count == 65
    extra = (folder / "ExtraAreaObstructions.lean").read_text()
    pattern = r"⟨⟨([\d, ]+)⟩, ⟨([\d, -]+)⟩, ⟨\[([\d, ]+)\], \[⟨\[(.*?)\], (\d+)⟩\]⟩⟩"
    extra_keys = []
    for key, row, excluded, weights, multiplier in re.findall(pattern, extra):
        weights = [(int(i), int(c)) for i, c in re.findall(r"\((\d+), (-?\d+)\)", weights)]
        assert all(x > 0 for x in integers(row))
        count += verify(integers(key), [integers(row)], integers(excluded), [(weights, int(multiplier))])
        extra_keys.append(integers(key))
    listed = re.findall(r"⟨([\d, ]+)⟩", (folder / "ExtraAreaData.lean").read_text())
    assert extra_keys == [integers(k) for k in listed] and len(extra_keys) == 9
    print(f"{len(records) + len(extra_keys)} masks and all {count} integer row identities verified")
