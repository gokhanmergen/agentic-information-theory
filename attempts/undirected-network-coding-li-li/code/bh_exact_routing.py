"""Check an integer path-flow certificate for the Braverman–He graph."""

import ast
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_graph():
    # These tables were generated from Appendix A by bh_export_routing.py.
    source = (HERE / "BHRouting.lean").read_text()
    edges = ast.literal_eval(
        source.split("def edges : List (Nat × Nat) := ", 1)[1].split("\n", 1)[0]
    )
    records = ast.literal_eval(
        source.split("def sessions : List (Nat × Nat × Nat) := ", 1)[1].split("def phi", 1)[0]
    )
    return edges, [(start, end) for start, end, _ in records]


def main():
    edges, sessions = read_graph()
    data = json.loads((HERE / "bh_exact_routing.json").read_text())
    denominator = data["denominator"]
    assert type(denominator) is int and denominator > 0
    assert len(edges) == 735 and len(sessions) == 157
    assert len({tuple(sorted(edge)) for edge in edges}) == len(edges)
    load = [0] * len(edges)
    demand = [0] * len(sessions)
    for session, path, weight in data["paths"]:
        assert 0 <= session < len(sessions)
        assert type(weight) is int and weight > 0
        assert len(path) == 5 and len(set(path)) == 5
        current, target = sessions[session]
        visited = {current}
        for edge in path:
            assert 0 <= edge < len(edges)
            left, right = edges[edge]
            assert current in (left, right)
            current = right if current == left else left
            assert current not in visited
            visited.add(current)
            load[edge] += weight
        assert current == target
        demand[session] += weight
    assert all(used == denominator for used in load)
    assert all(157 * total == 147 * denominator for total in demand)
    print(f"Verified {len(data['paths'])} paths, {len(edges)} saturated edges, and common rate 147/157.")


if __name__ == "__main__":
    main()
