"""Verify finite bounds for binary-additive perfect 4-hashing in dimension five."""

import argparse
from itertools import combinations
from pathlib import Path
from shutil import copyfileobj

from translation_subgroups import check_dual_planes, check_quadruples, encode, parity, planes


WITNESS = (
    (3, 20), (4, 19), (13, 18), (10, 16), (5, 25), (5, 24), (8, 21),
    (11, 17), (15, 22), (12, 16), (3, 29), (6, 10), (1, 30), (6, 24),
    (15, 20), (14, 21), (9, 18), (1, 10), (7, 24), (4, 9), (7, 17),
    (5, 16), (8, 18), (2, 12), (6, 9), (2, 17),
)
CANONICAL = frozenset(map(frozenset, ((1, 2, 3), (4, 8, 12), (5, 10, 15), (7, 9, 14))))


def verify_witness():
    words = [encode(v, WITNESS) for v in range(32)]
    assert len(set(words)) == 32
    flags = check_dual_planes(5, WITNESS)
    quadruples = check_quadruples(words)
    print(f"Length {len(WITNESS)}: {flags:,} dual flags and {quadruples:,} quadruples passed")


def exhaustion_formula(length):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool

    lines = sorted(planes(5), key=lambda line: tuple(sorted(line)))
    hyperplanes = {r: [line for line in lines if all(not parity(r & p) for p in line)]
                   for r in range(1, 32)}
    variable = {line: i for i, line in enumerate(lines, start=1)}
    pool = IDPool(start_from=len(lines) + 1)
    cnf = CNF()

    def at_most(literals, bound):
        return CardEnc.atmost(literals, bound, vpool=pool, encoding=EncType.seqcounter).clauses

    cnf.extend(at_most(list(variable.values()), length))
    for line in hyperplanes[16]:
        cnf.append([variable[line] if line in CANONICAL else -variable[line]])
    missing_line = frozenset(range(1, 16)).difference(*CANONICAL)
    point = min(missing_line)
    cnf.append([variable[frozenset((point, 16, point ^ 16))]])

    for normal, local in hyperplanes.items():
        if normal == 16:
            continue
        literals = [variable[line] for line in local]
        cnf.extend(at_most([-v for v in literals], len(local) - 4))
        for test in local:
            cnf.append([variable[line] for line in local if not line & test])

        # When two intersecting lines are chosen, at least five are needed here.
        lower_five = CardEnc.atleast(literals, 5, vpool=pool, encoding=EncType.seqcounter)
        guard = pool.id()
        cnf.extend([[-guard, *clause] for clause in lower_five.clauses])
        for left, right in combinations(local, 2):
            if left & right:
                cnf.append([-variable[left], -variable[right], guard])

    for point in range(1, 32):
        cnf.extend(at_most([variable[line] for line in lines if point in line], length - 16))
    return cnf, lines


def certify(length, cnf_path, proof_path):
    import pysolvers
    from pysat.solvers import Cadical195

    cnf, lines = exhaustion_formula(length)
    cnf.to_file(str(cnf_path))
    print(f"Length at most {length}: {cnf.nv:,} variables and {len(cnf.clauses):,} clauses",
          flush=True)
    with Cadical195(bootstrap_with=cnf, with_proof=True) as solver:
        result = solver.solve()
        if result:
            selected = [lines[v - 1] for v in solver.get_model() if 1 <= v <= len(lines)]
            masks = [tuple(sorted(line)[:2]) for line in selected]
            assert len(masks) <= length
            assert check_quadruples([encode(v, masks) for v in range(32)]) == 35960
            raise SystemExit(f"Found a witness: {masks}")

        # Stream the binary DRAT file to disk without decoding it in memory.
        pysolvers.flushpr(solver.prfp)
        solver.prfile.seek(0)
        with proof_path.open("wb") as output:
            copyfileobj(solver.prfile, output)
        print(f"UNSAT, {solver.accum_stats()['conflicts']:,} conflicts. "
              f"Replay {proof_path} against {cnf_path} with drat-trim.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exclude-length", choices=(20, 21, 22), type=int)
    parser.add_argument("--cnf", type=Path)
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    if args.exclude_length is not None:
        if args.cnf is None or args.proof is None or args.cnf == args.proof:
            parser.error("--exclude-length requires distinct --cnf and --proof paths")
        certify(args.exclude_length, args.cnf, args.proof)
    else:
        verify_witness()


if __name__ == "__main__":
    main()
