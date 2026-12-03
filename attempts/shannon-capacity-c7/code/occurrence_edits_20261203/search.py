"""Search occurrence-specific one-word edits in a pinned seven-cycle witness."""

import argparse
from collections import defaultdict
from functools import cache
import json
from math import prod
from pathlib import Path
import sys


def sources(repository):
    sys.path.insert(0, str(repository.resolve() / "continuation"))
    from all_positions import conflict_masks
    from verify_continuation import load, read, score, strict_floor, v

    return conflict_masks, load, read, score, strict_floor, v


def state_vector(flag):
    return (1, int(flag != 0), int(flag in (1, 2)), int(flag == 1) - int(flag == 2))


def counts(factors):
    size, hit, single, signed = map(prod, zip(*factors))
    return size, size - hit + (single - signed) // 2


def candidates(v, factors, neighbor_sets, flags):
    size = 7**5
    hits = [0] * size
    for index, neighbors in enumerate(neighbor_sets):
        for word in neighbors:
            hits[word] |= 1 << index
    for factor in factors:
        blockers = [None] * size
        multiple = -1
        for word in factor:
            for other in v.neighbors(word):
                blockers[other] = word if blockers[other] is None else multiple
        changes = defaultdict(list)
        for word, blocker in enumerate(blockers):
            if word in factor or blocker == multiple:
                continue
            old_flag = None if blocker is None else flags[blocker]
            new_flag = flags[word]
            if old_flag != new_flag:
                changes[(old_flag, new_flag)].append((hits[word], blocker, word))
        yield changes


def row_proposals(v, conflict_masks, books, factors, targets, baseline, score):
    flags = []
    for word in range(7**5):
        image = v.sstar(word)
        flags.append(int(image in targets[0]) + 2 * int(image in targets[1]))
    neighbor_sets = [v.nb(factor) for factor in factors]
    near = [[bool(a & b) for b in neighbor_sets] for a in factors]
    base = [tuple(map(sum, zip(*(state_vector(flags[x]) for x in f)))) for f in factors]
    possible = list(candidates(v, factors, neighbor_sets, flags))

    @cache
    def replacement(atom, old_flag, new_flag, forbidden):
        return next(
            ((removed, added) for mask, removed, added in possible[atom][old_flag, new_flag]
             if not mask & forbidden),
            None,
        )

    for width, rows in books.items():
        masks = conflict_masks(rows, near)
        positions = [[0] * len(factors) for _ in range(width)]
        for index, row in enumerate(rows):
            for position, atom in enumerate(row):
                positions[position][atom] |= 1 << index
        active = (1 << len(rows)) - 1
        side_size, side_outside = baseline[width]
        proposals = []
        for index, row in enumerate(rows):
            prefixes = [active ^ (1 << index)]
            for position, atom in enumerate(row):
                prefixes.append(prefixes[-1] & masks[position][atom])
            suffixes = [active] * (width + 1)
            for position in range(width - 1, -1, -1):
                suffixes[position] = suffixes[position + 1] & masks[position][row[position]]
            old_size, old_outside = counts([base[a] for a in row])
            for position, atom in enumerate(row):
                blockers = prefixes[position] & suffixes[position + 1]
                forbidden = sum(
                    1 << i for i, mask in enumerate(positions[position]) if mask & blockers
                )
                rest = [base[a] for j, a in enumerate(row) if j != position]
                for old_flag, new_flag in possible[atom]:
                    removed = (0, 0, 0, 0) if old_flag is None else state_vector(old_flag)
                    added = state_vector(new_flag)
                    new_factor = tuple(a - b + c for a, b, c in zip(base[atom], removed, added))
                    new_size, new_outside = counts([*rest, new_factor])
                    delta = (new_size - old_size, new_outside - old_outside)
                    if delta[0] == 0 and delta[1] <= 0:
                        continue
                    patch = replacement(atom, old_flag, new_flag, forbidden)
                    if patch is None:
                        continue
                    updated = (side_size + delta[0], side_outside + delta[1])
                    objective = score({**baseline, width: updated})
                    if objective > score(baseline):
                        proposals.append((objective, index, position, patch, delta))
        yield width, proposals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    conflict_masks, load, read, score, strict_floor, v = sources(args.repository)
    old, witness = read("previous-witness.json"), read("witness.json")
    factors, _, books, targets = load(old, witness)
    baseline = {int(k): (e["j"], e["q"]) for k, e in witness["edits"].items()}
    totals = baseline.copy()
    v.require(score(baseline) == int(witness["M"]), "starting integer")
    published = score(baseline)
    edits = []
    neighborhoods = cache(v.nb)
    for width, proposals in row_proposals(v, conflict_masks, books, factors, targets, baseline, score):
        rows = books[width]
        changed = {}
        extra = []
        for _, index, position, (removed, added), (dj, dq) in sorted(proposals, reverse=True):
            if index in changed:
                continue
            row = [factors[a] for a in rows[index]]
            factor = row[position]
            row[position] = (factor if removed is None else factor - {removed}) | {added}
            if any(
                all(neighborhoods(a) & b for a, b in zip(row, other)) for other in changed.values()
            ):
                continue
            j, q = totals[width]
            next_totals = {**totals, width: (j + dj, q + dq)}
            if score(next_totals) <= score(totals):
                continue
            changed[index] = row
            totals = next_totals
            edits.append([width, index, position, removed, added])
            extra.append(row[position])
        ids = {factor: i for i, factor in enumerate(factors)}
        augmented = list(factors)
        for factor in extra:
            if factor not in ids:
                ids[factor] = len(augmented)
                augmented.append(factor)
        result = [
            tuple(ids[a] for a in changed[i]) if i in changed else row
            for i, row in enumerate(rows)
        ]
        v.require(v.entire_code(result, augmented, *targets) == totals[width], "exact side book")
        print(width, len(proposals), len(changed), totals[width], flush=True)
    result = score(totals)
    v.require(result > published, "strict gain")
    floor = strict_floor(result)
    args.output.write_text(json.dumps(
        {"edits": edits, "counts": totals, "cardinality": str(result), "root_floor_1e18": floor},
        indent=2,
    ) + "\n")
    print("Strict root floor times 10^18:", floor)


if __name__ == "__main__":
    main()
