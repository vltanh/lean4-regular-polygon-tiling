# Verification

## Lean proofs

Run the checks from the repository root with the toolchain in
[`lean-toolchain`](../lean-toolchain). Comparator uses Bubblewrap and
checks the statements in the [Challenge](../Palomar/Challenge.lean)
against [Solution](../Palomar/Solution.lean).

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

The audit checks public and private declarations in the library and
Solution. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. [Audit script](../scripts/Audit.lean)

## Arithmetic replays

Install the Python packages in [`scripts/requirements.txt`](../scripts/requirements.txt).
The Python scripts replay the angle enumeration, the area constraints, and
the export of the exceptional-shape certificates.

```sh
python3 scripts/regular_polygon_checker.py
python3 scripts/verify_angle_search.py
python3 scripts/export_certificates.py --check
python3 scripts/verify_area_weights.py
python3 scripts/verify_cap_free.py
```

The [C++17 replay](../scripts/verify_large_orders.cpp) checks the bounded
orders from 25 through 420 using exact integer arithmetic.

```sh
c++ -std=c++17 -O3 scripts/verify_large_orders.cpp -o /tmp/verify_large_orders
/tmp/verify_large_orders
```
