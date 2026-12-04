"""Replay repeated local exchanges of five-symbol factors in a C7 code."""

import argparse
from copy import deepcopy
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.with_name("two_word_exchanges_20261203")
sys.path.insert(0, str(PREVIOUS))
from search_exchanges import search
from verify_exchanges import ROOT_FLOOR, load_seed, replace_factors, sources


def replay_round(v, score, books, factors, targets, step, previous):
    v.require(all(len(removed) <= 2 and len(removed) <= len(added) <= len(removed) + 1
                  for _, _, _, removed, added in step["edits"]), "edit radius")
    updated = replace_factors(v, factors, books, step["edits"])
    counts = {width: v.entire_code(book, factors, *targets) for width, book in updated.items()}
    v.require(counts == {int(k): tuple(jq) for k, jq in step["counts"].items()},
              "verified rectangle counts")
    result = score(counts)
    v.require(result > previous and result == int(step["cardinality"]), "exact terminal gain")
    return updated, counts, result


def terminal_floor(v, result, expected):
    v.require(expected**700 < result * 10**12600 < (expected + 1)**700, "strict root enclosure")
    print(f"Terminal cardinality: {result}")
    whole, fractional = divmod(expected, 10**18)
    print(f"Strict lower endpoint: {whole}.{fractional:018d}")


def independent_replay(v, original, books, factors, counts, result):
    import replay_geometry

    witness = deepcopy(original)
    ids = {label: i for i, label in enumerate(v.LABELS)}
    for width, book in books.items():
        k = str(width)
        entry = witness["edits"][k]
        used = sorted({atom for row in book for atom in row})
        local = {atom: i for i, atom in enumerate(used)}
        entry["sets"] = [sorted(factors[atom]) for atom in used]
        entry["edits"] = [[i, j, local[atom]] for i, row in enumerate(book)
                          for j, atom in enumerate(row) if atom != ids[v.SPEC["codes"][k][i][j]]]
        entry["j"], entry["q"] = counts[width]
    witness["profiles"] = [list(profile) for profile in v.branches(counts, True)]
    witness["M"] = str(result)
    replay_geometry.CERT = witness
    replay_geometry.run(replay_geometry.HERE / "upstream")



def terminal_exchanges(v, counts, result):
    sys.path.insert(0, str(HERE.with_name("terminal_exchanges_20261127")))
    from search_connected_terminal import solve
    from search_terminal import induced_separation, separated

    rule = {label: [tuple(word) for word in words.split()] for label, words in v.S3.items()}
    graph = [induced_separation(rule)] * 4
    lifts = [v.lift(profile) for profile in v.branches(counts, True)]
    weights = {label: sum(prod(lift[x] for lift, x in zip(lifts, word)) for word in words)
               for label, words in rule.items()}
    word_weights = {word: prod(weights[x] for x in word) for word in product(v.LABELS, repeat=4)}
    code = [tuple(word) for word in v.K4]
    v.require(len(set(code)) == len(code) and
              all(separated(a, b, graph) for a, b in combinations(code, 2)), "terminal code")
    v.require(sum(word_weights[word] for word in code) == result, "terminal exchange baseline")
    witness, gain, stats = solve(code, word_weights, graph, 6, report=True)
    v.require(witness is None and gain == 0, "terminal radius-six obstruction")
    v.require(sum(total for total, _ in stats) == 103689 and
              sum(exact for _, exact in stats) == 97051, "terminal exchange totals")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--independent", action="store_true", help="replay the NumPy geometry checker")
    parser.add_argument("--search", action="store_true", help="rerun each search before checking")
    parser.add_argument("--terminal-exchanges", action="store_true",
                        help="verify the terminal obstruction using C7_TANG_SOURCE")
    args = parser.parse_args()
    _, load, read, score, strict_floor, v = sources(args.repository)
    certificate = json.loads((HERE / "witness.json").read_text())
    seed = json.loads((PREVIOUS / "witness.json").read_text())
    original, factors, books, targets, _ = load_seed(load, read, v)
    counts = {k: v.entire_code(book, factors, *targets) for k, book in books.items()}
    v.require(score(counts) == int(read_previous_cardinality()), "inherited seed cardinality")
    books, counts, previous = replay_round(v, score, books, factors, targets, seed, score(counts))
    v.require(strict_floor(previous) == ROOT_FLOOR, "inherited root endpoint")
    for i, step in enumerate(certificate["rounds"], 1):
        print(f"Round {i}, {len(step['edits'])} edits", flush=True)
        if args.search:
            current = {"counts": counts, "cardinality": str(previous)}
            result = search(args.repository, lambda *_: (original, factors, books, targets, current))
            v.require(json.loads(json.dumps(result)) == step, "search reproduction")
        books, counts, previous = replay_round(v, score, books, factors, targets, step, previous)
    terminal_floor(v, previous, certificate["root_floor_1e18"])
    if args.terminal_exchanges:
        terminal_exchanges(v, counts, previous)
    if args.independent:
        independent_replay(v, original, books, factors, counts, previous)


def read_previous_cardinality():
    earlier = PREVIOUS.with_name("occurrence_edits_20261203") / "witness.json"
    return json.loads(earlier.read_text())["cardinality"]


if __name__ == "__main__":
    main()
