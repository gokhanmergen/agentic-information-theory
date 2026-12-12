"""Convert the six-user Shannon certificates into Lean data."""

import itertools
import json
import math
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path


def swaps(permutation):
    """Factor a permutation into the swaps that Lean composes left to right."""
    current = list(range(len(permutation)))
    factors = []
    for i, target in enumerate(permutation):
        actual = current[i]
        if actual != target:
            factors.append((actual, target))
            j = current.index(target)
            current[i], current[j] = current[j], current[i]
    assert tuple(current) == tuple(permutation)
    return "[" + ", ".join(f"({i}, {j})" for i, j in factors) + "]"


def masks(indices):
    return sum(1 << i for i in indices)


def first_selected(mask, count):
    """Move the selected indices into the first positions."""
    order = sorted(range(count), key=lambda i: (not (mask & (1 << i)), i))
    return tuple(order.index(i) for i in range(count))


def normalizer(n, k, demands):
    """Find a representative and the permutations witnessing it."""
    full = (1 << n) - 1
    broadcast_start = n + k
    profiles = tuple(tuple(sorted(Counter(d).values())) for d in demands)

    @cache
    def relabelings(active):
        result = []
        for target in itertools.permutations(range(len(demands)), len(active)):
            if any(profiles[a] != profiles[t] for a, t in zip(active, target, strict=True)):
                continue
            target_broadcasts = masks(broadcast_start + t for t in target)
            for sigma in itertools.permutations(range(k)):
                image = {}
                pairs = (
                    (demands[a][i], demands[t][sigma[i]])
                    for a, t in zip(active, target, strict=True) for i in range(k)
                )
                if any(image.setdefault(x, y) != y for x, y in pairs):
                    continue
                if len(image.values()) != len(set(image.values())):
                    continue
                missing = sorted(set(range(n)) - image.keys())
                unused = sorted(set(range(n)) - set(image.values()))
                for rest in itertools.permutations(unused):
                    complete = image | dict(zip(missing, rest, strict=True))
                    result.append((tuple(complete[i] for i in range(n)), sigma, target_broadcasts))
        return result

    def image(mask, pi, sigma, broadcast_mask):
        return (
            masks(pi[i] for i in range(n) if mask & (1 << i))
            | masks(n + sigma[i] for i in range(k) if mask & (1 << (n + i)))
            | broadcast_mask
        )

    @cache
    def canonical(mask):
        active = tuple(i for i in range(len(demands)) if mask & (1 << (broadcast_start + i)))
        closed = mask
        for a in active:
            closed |= masks({demands[a][i] for i in range(k) if mask & (1 << (n + i))})
        if closed & full == full:
            return full, f"⟨{full}, [], []⟩"
        if active:
            representative, pi, sigma = min(
                (image(closed, pi, sigma, target), pi, sigma)
                for pi, sigma, target in relabelings(active)
            )
        else:
            pi = first_selected(mask, n)
            sigma = first_selected(mask >> n, k)
            representative = image(closed, pi, sigma, 0)
        return representative, f"⟨{representative}, {swaps(pi)}, {swaps(sigma)}⟩"

    return canonical


def convert(source):
    data = json.loads(source.read_text())
    n, k = data["N"], data["K"]
    demand_names = data["demands"]
    demands = tuple(tuple(int(x) - 1 for x in d) for d in demand_names)
    assert k == 6 and len(demands) == len(set(demands))
    assert not data["nonneg"], "Unsupported nonnegativity rows"
    files = [f"W{i + 1}" for i in range(n)]
    caches = [f"Z{i + 1}" for i in range(k)]
    broadcasts = ["X" + d for d in demand_names]
    position = {label: i for i, label in enumerate(files + caches + broadcasts)}

    def encode(labels):
        return masks({position[x] for x in labels})

    scale = math.lcm(
        *(Fraction(row["weight"]).denominator
          for key in ("elemental", "file_entropy", "cache", "rate") for row in data[key])
    )

    def weight(row):
        scaled = scale * Fraction(row["weight"])
        assert scaled.denominator == 1
        return int(scaled)

    canonical = normalizer(n, k, demands)
    balance = Counter()
    rows = []
    for row in data["elemental"]:
        w = weight(row)
        assert row["type"] == "I(i;j|K)" and w >= 0
        base = set(row["K"])
        left, right = encode(base | {row["i"]}), encode(base | {row["j"]})
        witnesses = []
        for mask, sign in [(left, 1), (right, 1), (left | right, -1), (left & right, -1)]:
            representative, witness = canonical(mask)
            balance[representative] += sign * w
            witnesses.append(witness)
        rows.append(f"⟨{w}, {left}, {right}, " + ", ".join(witnesses) + "⟩")

    extras = []
    rhs = 0
    for row in data["file_entropy"]:
        mask, w = encode(row["set"]), weight(row)
        assert mask == (1 << len(row["set"])) - 1
        extras.append((mask, w))
        rhs += w * len(row["set"])

    limits = {"cache": Counter(), "rate": Counter()}
    for key, field, expected in [("cache", "Z", caches), ("rate", "X", broadcasts)]:
        for row in data[key]:
            assert row[field] in expected
            mask, _ = canonical(encode([row[field]]))
            w = weight(row)
            assert w >= 0
            limits[key][mask] += w
        extras.extend((mask, -w) for mask, w in sorted(limits[key].items()))

    for mask, coefficient in extras:
        balance[mask] += coefficient
    # The empty-set coefficient can be cancelled because its entropy is zero.
    extras.append((0, -balance.pop(0, 0)))
    assert all(coefficient == 0 for coefficient in balance.values())
    assert data["claim"]["R_coeff"] == "1"
    assert sum(limits["rate"].values()) == scale
    assert sum(limits["cache"].values()) == scale * Fraction(data["claim"]["M_coeff"])
    assert rhs == scale * Fraction(data["claim"]["rhs"])

    chunks = [rows[i:i + 24] for i in range(0, len(rows), 24)]
    code = [
        "import InfoTheory.PaperProofs.CachingSixConverseSupport.Replay",
        "",
        f"/-! Certificate data generated from `{source.name}` by `generate.py`. -/",
        "",
        "open Finset",
        "open InfoTheory.PaperProofs.CodedCachingAnalyticT1",
        "",
        f"namespace InfoTheory.PaperProofs.CachingSixConverse.Files{n}",
        "",
        f"def demands : Demands {n} :=",
        "  ⟨[" + ", ".join("![" + ", ".join(map(str, d)) + "]" for d in demands) + "]⟩",
        "",
    ]
    for i, chunk in enumerate(chunks):
        code.extend([
            f"private def rows{i} : List (Row {n}) := [",
            "  " + ",\n  ".join(chunk),
            "]",
            "",
        ])
    names = [f"rows{i}" for i in range(len(chunks))]
    code.extend([
        f"private def rows : List (Row {n}) :=",
        "  " + " ++ ".join(names),
        "",
        "private def extras : List Term := [",
        "  " + ", ".join(f"({mask}, {w})" for mask, w in extras),
        "]",
        "",
        "set_option maxRecDepth 8192 in",
        "set_option maxHeartbeats 0 in",
        "private theorem rows_checked : rows.all (Row.check demands) = true := by",
        "  simp only [rows, List.all_append]",
    ])
    for name in names:
        code.extend([
            f"  have h_{name} : {name}.all (Row.check demands) = true := by decide +kernel",
        ])
    code.extend([
        "  simp only [" + ", ".join(f"h_{name}" for name in names) + ", Bool.true_and]",
        "",
        "set_option maxRecDepth 8192 in",
        "set_option maxHeartbeats 0 in",
        "private theorem balanced : normalize (rows.flatMap Row.terms ++ extras) = [] := by",
        "  decide +kernel",
        "",
        f"theorem rank_converse {{M R : ℝ}} (H : CachingRank {n} 6 M R) (hH : H.Symmetric) :",
        f"    {data['claim']['rhs']} ≤ R + ({data['claim']['M_coeff']}) * M := by",
        "  let value := H.rank ∘ decodeSet demands",
        "  have hs := rows_sound H hH demands rows rows_checked",
        "  have hbal := eval_normalize value (rows.flatMap Row.terms ++ extras)",
        "  rw [balanced, eval_nil, eval_append] at hbal",
        "  change 0 ≤ eval value (rows.flatMap Row.terms) at hs",
    ])
    bound_hypotheses = []
    for mask in sorted(limits["cache"]):
        i = mask.bit_length() - 1 - n
        assert mask == 1 << (n + i) and 0 <= i < k
        bound_hypotheses.append(f"hZ{i}")
        code.extend([
            f"  have hZ{i} : value {mask} ≤ M := by",
            "    change H.rank (decodeSet demands _) ≤ _",
            f"    rw [show decodeSet demands {mask} = {{cache {i}}} by decide]",
            f"    exact H.cache_le {i}",
        ])
    for mask in sorted(limits["rate"]):
        i = mask.bit_length() - 1 - n - k
        assert mask == 1 << (n + k + i) and 0 <= i < len(demands)
        bound_hypotheses.append(f"hX{i}")
        code.extend([
            f"  have hX{i} : value {mask} ≤ R := by",
            "    change H.rank (decodeSet demands _) ≤ _",
            f"    rw [show decodeSet demands {mask} = {{broadcast (demands.values[{i}])}} by decide]",
            f"    exact H.broadcast_le (demands.values[{i}])",
        ])
    for i in range(1, n + 1):
        mask = (1 << i) - 1
        code.extend([
            f"  have hW{i} : value {mask} = {i} := by",
            f"    let files := (univ : Finset (Fin {n})).filter fun i => i.val < {i}",
            "    change H.rank (decodeSet demands _) = _",
            f"    rw [show decodeSet demands {mask} = files.image file by decide +revert, H.files]",
            f"    exact_mod_cast (show files.card = {i} by decide +revert)",
        ])
    code.extend([
        "  have h0 : value 0 = 0 := by",
        "    change H.rank (decodeSet demands 0) = 0",
        "    rw [show decodeSet demands 0 = ∅ by decide]",
        "    exact H.rank.empty",
        "  simp only [extras, eval_cons, eval_nil] at hbal",
        "  rw [" + ", ".join(f"hW{i}" for i in range(1, n + 1)) + ", h0] at hbal",
        "  norm_num at hbal",
        "  linarith only [" + ", ".join(["hbal", "hs"] + bound_hypotheses) + "]",
        "",
        "run_cmd do",
        "  let extra := (← Lean.collectAxioms ``rank_converse).filter",
        "    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax",
        "  unless extra.isEmpty do",
        '    throwError "rank_converse depends on disallowed axioms: {extra}"',
        "",
        f"end InfoTheory.PaperProofs.CachingSixConverse.Files{n}",
        "",
    ])
    return n, "\n".join(code)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    default = (
        here.parents[3] / "attempts" / "coded-caching-exact-tradeoff" / "code"
        / "t2-multidemand" / "certificates"
    )
    sources = list(map(Path, sys.argv[1:])) or sorted(default.glob("N*K6_t2.json"))
    assert sources, "No certificate files"
    for source in sources:
        n, output = convert(source)
        (here / f"Files{n}.lean").write_text(output)
