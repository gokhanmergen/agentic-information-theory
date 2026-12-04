"""Find one-rectangle replacements using zero, one, or two deletions."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
import json
from math import prod
from pathlib import Path

from verify_exchanges import load_seed, sources


def row_counts(profiles):
    size, singles, signed = map(prod, zip(*profiles))
    return size, (singles - signed) // 2


def options_by_profile(factor, outsiders, flags, neighbors):
    """Keep one separated replacement for each change in the flag histogram."""
    zero, one, two = [], defaultdict(list), defaultdict(list)
    for word in outsiders:
        blockers = tuple(sorted(neighbors(word) & factor))
        if not blockers:
            zero.append(word)
        elif len(blockers) == 1:
            one[blockers[0]].append(word)
        elif len(blockers) == 2:
            two[blockers].append(word)

    best = {}

    def offer(removed, added):
        profile = tuple(
            sum(flags[y] == f for y in added) - sum(flags[x] == f for x in removed)
            for f in (1, 2, 3)
        )
        best.setdefault(profile, (removed, added))

    for word in zero:
        offer((), (word,))
    for old, choices in one.items():
        for word in choices:
            offer((old,), (word,))
        for x, y in combinations(zero + choices, 2):
            if y not in neighbors(x):
                offer((old,), (x, y))
    for x, y in sorted(set(two) | set(combinations(sorted(one), 2))):
        pool = zero + one.get(x, []) + one.get(y, []) + two.get((x, y), [])
        for i, z in enumerate(pool):
            separated = [w for w in pool[i + 1:] if w not in neighbors(z)]
            for w in separated:
                offer((x, y), (z, w))
            for w, u in combinations(separated, 2):
                if u not in neighbors(w):
                    offer((x, y), (z, w, u))
    return best


def search(repository, seed_loader=load_seed):
    conflict_masks, load, read, score, _, v = sources(repository)
    _, factors, books, targets, seed = seed_loader(load, read, v)
    counts = {int(k): tuple(jq) for k, jq in seed["counts"].items()}
    original = score(counts)
    v.require(original == int(seed["cardinality"]), "seed objective")

    flags = [
        int(v.sstar(x) in targets[0]) + 2 * int(v.sstar(x) in targets[1])
        for x in range(7**5)
    ]
    v.require(0 not in flags, "target neighborhoods cover the factor alphabet")
    neighborhoods = cache(v.nb)
    touches = [0] * len(flags)
    for i, factor in enumerate(factors):
        for word in neighborhoods(factor):
            touches[word] |= 1 << i
    near = [[bool(a & neighborhoods(b)) for b in factors] for a in factors]
    profiles = [
        (len(factor), sum(flags[x] != 3 for x in factor),
         sum((flags[x] == 1) - (flags[x] == 2) for x in factor))
        for factor in factors
    ]

    @cache
    def options(atom, forbidden):
        factor = factors[atom]
        words = (x for x in range(len(flags)) if x not in factor and not touches[x] & forbidden)
        return options_by_profile(factor, words, flags, v.neighbors)

    edits = []
    for width, book in books.items():
        masks = conflict_masks(book, near)
        positions = [[0] * len(factors) for _ in range(width)]
        for i, row in enumerate(book):
            for j, atom in enumerate(row):
                positions[j][atom] |= 1 << i
        active = (1 << len(book)) - 1
        baseline = score(counts)
        j_total, q_total = counts[width]
        proposals = []
        for i, row in enumerate(book):
            prefix = [active ^ (1 << i)]
            for j, atom in enumerate(row):
                prefix.append(prefix[-1] & masks[j][atom])
            suffix = [active] * (width + 1)
            for j in range(width - 1, -1, -1):
                suffix[j] = suffix[j + 1] & masks[j][row[j]]
            old_j, old_q = row_counts([profiles[atom] for atom in row])
            for j, atom in enumerate(row):
                blockers = prefix[j] & suffix[j + 1]
                forbidden = sum(1 << a for a, mask in enumerate(positions[j]) if mask & blockers)
                choices = options(atom, forbidden)
                if not choices:
                    continue
                other = [profiles[a] for col, a in enumerate(row) if col != j]
                size, singles, signed = profiles[atom]
                best = baseline
                proposal = None
                for (c1, c2, c3), (removed, added) in choices.items():
                    changed = (size + c1 + c2 + c3, singles + c1 + c2, signed + c1 - c2)
                    new_j, new_q = row_counts([*other, changed])
                    dj, dq = new_j - old_j, new_q - old_q
                    if dj == dq == 0:
                        continue
                    value = score({**counts, width: (j_total + dj, q_total + dq)})
                    if value > best:
                        best = value
                        proposal = value, i, j, removed, added, (dj, dq)
                if proposal is not None:
                    proposals.append(proposal)

        changed_rows = {}
        for _, i, j, removed, added, (dj, dq) in sorted(proposals, reverse=True):
            if i in changed_rows:
                continue
            row = [factors[atom] for atom in book[i]]
            row[j] = (row[j] - set(removed)) | set(added)
            if any(all(neighborhoods(a) & b for a, b in zip(row, old))
                   for old in changed_rows.values()):
                continue
            j_total, q_total = counts[width]
            trial = {**counts, width: (j_total + dj, q_total + dq)}
            if score(trial) <= score(counts):
                continue
            changed_rows[i] = row
            counts = trial
            edits.append((width, i, j, removed, added))
        print(width, len(proposals), len(changed_rows), counts[width], flush=True)
    result = score(counts)
    v.require(result > original, "strict terminal gain")
    return {"edits": edits, "counts": counts, "cardinality": str(result)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = search(args.repository)
    edits = ",\n".join("    " + json.dumps(edit) for edit in result.pop("edits"))
    fields = json.dumps(result, indent=2)
    args.output.write_text('{\n  "edits": [\n' + edits + "\n  ],\n" + fields[2:] + "\n")


if __name__ == "__main__":
    main()
