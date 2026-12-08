#!/usr/bin/env python3
"""Copy the library definitions into the standalone Challenge, or check the copy."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFS = ROOT / "RegularPolygonTiling" / "Defs.lean"
CHALLENGE = ROOT / "Palomar" / "Challenge.lean"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def block(text: str, path: Path) -> tuple[int, int]:
    start, end = text.find(BEGIN), text.find(END)
    if start < 0 or end < start or text.count(BEGIN) != 1 or text.count(END) != 1:
        raise SystemExit(f"{path.name} must contain one pair of shared definition markers")
    return start, end + len(END)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify that the copy matches")
    args = parser.parse_args()

    definitions = DEFS.read_text(encoding="utf-8")
    challenge = CHALLENGE.read_text(encoding="utf-8")
    ds, de = block(definitions, DEFS)
    cs, ce = block(challenge, CHALLENGE)
    shared = definitions[ds:de]
    if args.check:
        if challenge[cs:ce] != shared:
            raise SystemExit("Run python3 scripts/sync_challenge_defs.py to synchronize the Challenge")
        print("Challenge definitions match the library")
    else:
        CHALLENGE.write_text(challenge[:cs] + shared + challenge[ce:], encoding="utf-8")


if __name__ == "__main__":
    main()
