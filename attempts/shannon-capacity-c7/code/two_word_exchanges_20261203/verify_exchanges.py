"""Verify the seven-cycle witness with replacements of up to two words."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.with_name("occurrence_edits_20261203")
sys.path.insert(0, str(PREVIOUS))
from search import sources


PREVIOUS_FLOOR = 3258840604881135558
ROOT_FLOOR = 3258840604885446188


def replace_factors(v, factors, books, edits):
    """Apply one set replacement per address, relative to the input books."""
    grid = {width: [list(row) for row in book] for width, book in books.items()}
    ids = {factor: i for i, factor in enumerate(factors)}
    edited = set()
    for width, index, column, removed, added in edits:
        address = width, index, column
        v.require(address not in edited and width in grid, "distinct edit address")
        v.require(0 <= index < len(grid[width]) and 0 <= column < width, "edit address")
        edited.add(address)
        row = grid[width][index]
        factor = factors[row[column]]
        delete, insert = set(removed), set(added)
        v.require(len(delete) == len(removed) and len(insert) == len(added), "distinct words")
        v.require(delete <= factor and not insert & factor, "replacement membership")
        v.require(all(0 <= word < 7**5 for word in insert), "replacement word range")
        new = (factor - delete) | insert
        if new not in ids:
            ids[new] = len(factors)
            factors.append(new)
        row[column] = ids[new]
    return grid


def load_seed(load, read, v):
    original = read("witness.json")
    factors, _, books, targets = load(read("previous-witness.json"), original)
    data = json.loads((PREVIOUS / "witness.json").read_text())
    first_edits = [
        (width, row, column, [] if removed is None else [removed], [added])
        for width, row, column, removed, added in data["edits"]
    ]
    grid = replace_factors(v, factors, books, first_edits)
    return original, factors, grid, targets, data


def check(repository, data, independent):
    _, load, read, score, strict_floor, v = sources(repository)
    original, factors, books, targets, seed = load_seed(load, read, v)
    counts = {k: v.entire_code(book, factors, *targets) for k, book in books.items()}
    v.require(all(counts[k] == tuple(seed["counts"][str(k)]) for k in counts), "previous books")
    before = score(counts)
    v.require(before == int(seed["cardinality"]) and strict_floor(before) == PREVIOUS_FLOOR,
              "previous exact bound")
    v.require(all(len(removed) <= 2 and len(removed) <= len(added) <= len(removed) + 1
                  for _, _, _, removed, added in data["edits"]), "edit radius")
    final = replace_factors(v, factors, books, data["edits"])
    seed_factors = len(v.LABELS)
    ids = dict(zip(v.LABELS, range(seed_factors)))
    witness = deepcopy(original)
    for width, book in final.items():
        entry = witness["edits"][str(width)]
        # Export replacements relative to the original Inan rows.
        named_rows = v.SPEC["codes"][str(width)]
        used = sorted({atom for row in book for atom in row})
        local = {atom: i for i, atom in enumerate(used)}
        entry["sets"] = [sorted(factors[atom]) for atom in used]
        entry["edits"] = [
            [i, j, local[atom]]
            for i, row in enumerate(book) for j, atom in enumerate(row)
            if atom != ids[named_rows[i][j]]
        ]
        entry["j"], entry["q"] = v.entire_code(book, factors, *targets)
        v.require((entry["j"], entry["q"]) == tuple(data["counts"][str(width)]), "new books")
        counts[width] = entry["j"], entry["q"]
        print(width, len(book), counts[width], flush=True)

    result = score(counts)
    v.require(result > before and result == int(data["cardinality"]), "exact terminal improvement")
    v.require(strict_floor(result) == ROOT_FLOOR, "strict root interval")
    print("700th root strictly between 3.258840604885446188 and 3.258840604885446189")
    print("Terminal cardinality:", result)
    if independent:
        import replay_geometry

        witness["profiles"] = [list(profile) for profile in v.branches(counts, True)]
        witness["M"] = str(result)
        replay_geometry.CERT = witness
        replay_geometry.run(replay_geometry.HERE / "upstream")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--witness", type=Path, default=HERE / "witness.json")
    parser.add_argument("--independent", action="store_true", help="also replay the NumPy checker")
    args = parser.parse_args()
    check(args.repository, json.loads(args.witness.read_text()), args.independent)


if __name__ == "__main__":
    main()
