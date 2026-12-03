"""Check occurrence-specific edits against the pinned geometric construction."""

import argparse
from copy import deepcopy
import json
from pathlib import Path

from search import sources


PUBLISHED_FLOOR = 3258840604877847172


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--witness", type=Path, default=Path(__file__).with_name("witness.json"))
    parser.add_argument("--independent", action="store_true", help="also replay the NumPy verifier")
    args = parser.parse_args()
    _, load, read, score, strict_floor, v = sources(args.repository)
    old, original = read("previous-witness.json"), read("witness.json")
    factors, _, books, targets = load(old, original)
    data = json.loads(args.witness.read_text())
    witness = deepcopy(original)
    patches = {width: [] for width in books}
    addresses = set()
    for width, row, position, remove, add in data["edits"]:
        address = (width, row, position)
        v.require(width in books and address not in addresses, "width or repeated patch")
        v.require(0 <= row < len(books[width]) and 0 <= position < width, "patch address")
        addresses.add(address)
        initial = factors[books[width][row][position]]
        v.require(0 <= add < 7**5 and add not in initial, "patch addition")
        v.require(remove is None or remove in initial, "patch deletion")
        altered = (initial if remove is None else initial - {remove}) | {add}
        patches[width].append((row, position, altered))
    base = list(map(frozenset, v.families().values()))
    ids = dict(zip(v.LABELS, range(len(base))))
    totals = {}
    for width, rows in books.items():
        original_data = original["edits"][str(width)]
        v.require(v.entire_code(rows, factors, *targets) == (original_data["j"], original_data["q"]),
                  "original geometry and counts")
        entry = witness["edits"][str(width)]
        entries = {(row, position): which for row, position, which in entry["edits"]}
        for row, position, altered in patches[width]:
            entries[row, position] = len(entry["sets"])
            entry["sets"].append(sorted(altered))
        entry["edits"] = [[row, position, which] for (row, position), which in sorted(entries.items())]
        atoms = base.copy()
        updated_rows = v.expanded(width, atoms, ids, entry)
        current = v.entire_code(updated_rows, atoms, *targets)
        v.require(current == tuple(data["counts"][str(width)]), "updated geometry and counts")
        totals[width] = current
        entry["j"], entry["q"] = current
        print(width, len(patches[width]), current)
    published = score({int(k): (e["j"], e["q"]) for k, e in original["edits"].items()})
    v.require(published == int(original["M"]) and strict_floor(published) == PUBLISHED_FLOOR,
              "starting cardinality and root")
    result = score(totals)
    floor = strict_floor(result)
    v.require(result > published and result == int(data["cardinality"]), "strict exact gain")
    v.require(floor == data["root_floor_1e18"] > PUBLISHED_FLOOR, "strict root enclosure")
    print("Terminal cardinality:", result)
    print("Strict root floor times 10^18:", floor)
    if args.independent:
        import replay_geometry

        witness["profiles"] = [list(profile) for profile in v.branches(totals, True)]
        witness["M"] = str(result)
        replay_geometry.CERT = witness
        replay_geometry.run(replay_geometry.HERE / "upstream")


if __name__ == "__main__":
    main()
