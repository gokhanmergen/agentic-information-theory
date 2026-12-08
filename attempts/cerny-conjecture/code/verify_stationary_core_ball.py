#!/usr/bin/env python3
"""
Reproducible exact verification script for:
  Core-Ball Martingale Extending Lemmas, Stationary-Vector Automata with d
  Exceptional States, and Quasi-Eulerian Automata of Arbitrary Degree d.

Uses only Python standard library (fractions.Fraction for exact linear algebra).
Exits with status 0 iff every analytical bound and finite exhaustive/sampled
automaton check passes without exception.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
import random
import sys


# ---------------------------------------------------------------------------
# Exact rational linear algebra for stationary distributions
# ---------------------------------------------------------------------------

def solve_stationary(transitions, weights):
    """
    Given transitions[a][q] = q.a for a in range(k), q in range(n),
    and exact Fraction weights[a] > 0 summing to 1,
    returns the unique exact stationary vector pi (as a list of Fractions)
    normalized to sum to 1, or None if not unique / not strictly positive.
    """
    n = len(transitions[0])
    k = len(transitions)
    # Build A = P^T - I (n x n), where P[u][v] = sum_{a: u.a == v} weights[a]
    A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for u in range(n):
        A[u][u] -= 1
        for a in range(k):
            v = transitions[a][u]
            A[v][u] += weights[a]
    # Replace last row with sum_q pi[q] = 1
    M = [row[:] + [Fraction(0)] for row in A[:-1]]
    M.append([Fraction(1)] * n + [Fraction(1)])

    # Gaussian elimination over Q
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return None
        M[col], M[pivot] = M[pivot], M[col]
        piv_val = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= piv_val
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= factor * M[col][j]

    pi = [M[i][n] for i in range(n)]
    if any(x <= 0 for x in pi):
        return None
    # Verify exact stationarity pi^T P == pi^T
    for v in range(n):
        lhs = Fraction(0)
        for u in range(n):
            for a in range(k):
                if transitions[a][u] == v:
                    lhs += pi[u] * weights[a]
        assert lhs == pi[v], f"Stationarity failed at state {v}"
    return pi


def is_synchronizing_and_rt(transitions):
    """
    Exact BFS on the subset automaton (bitmask representation) to decide
    synchronizability and compute the exact reset threshold rt(A).
    """
    n = len(transitions[0])
    k = len(transitions)
    full = (1 << n) - 1
    dist = {full: 0}
    q = deque([full])
    while q:
        mask = q.popleft()
        d = dist[mask]
        if mask & (mask - 1) == 0:
            return True, d
        for a in range(k):
            nxt = 0
            m = mask
            while m:
                lsb = m & -m
                st = lsb.bit_length() - 1
                nxt |= 1 << transitions[a][st]
                m ^= lsb
            if nxt not in dist:
                dist[nxt] = d + 1
                q.append(nxt)
    return False, None


def all_pairs_distances(transitions):
    """Shortest directed path lengths dist[u][v] in the transition graph."""
    n = len(transitions[0])
    k = len(transitions)
    INF = 10**9
    dist = [[INF] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for a in range(k):
                v = transitions[a][u]
                if dist[s][v] == INF:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    return dist


def shortest_weight_extending_length(transitions, pi, S_mask):
    """
    Exact shortest length of a nonempty word w such that pi(S w^-1) > pi(S),
    computed by BFS over preimages S -> S a^-1.
    """
    n = len(transitions[0])
    k = len(transitions)
    # Precompute reverse transitions rev[a][v] = bitmask of {u : u.a == v}
    rev = [[0] * n for _ in range(k)]
    for a in range(k):
        for u in range(n):
            rev[a][transitions[a][u]] |= 1 << u

    def weight(mask):
        w = Fraction(0)
        for i in range(n):
            if (mask >> i) & 1:
                w += pi[i]
        return w

    target_w = weight(S_mask)
    seen = {S_mask}
    q = deque([(S_mask, 0)])
    while q:
        cur, d = q.popleft()
        for a in range(k):
            pre = 0
            m = cur
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                pre |= rev[a][v]
                m ^= lsb
            if weight(pre) > target_w:
                return d + 1
            if pre not in seen:
                seen.add(pre)
                q.append((pre, d + 1))
    raise AssertionError("No extending word found for synchronizing strongly connected DFA!")


# ---------------------------------------------------------------------------
# Generators for real synchronizing automata (general + quasi-Eulerian)
# ---------------------------------------------------------------------------

def generate_quasi_eulerian_dfa(n, d, k, rng):
    r"""
    Construct a random quasi-Eulerian DFA of degree d on {0..n-1} with
    k letters of equal weight 1/k, where:
      Y = {0, ..., n-d-2}  (each y in Y has total in-degree k, all from Q \ X)
      s = n - d - 1
      X = {n - d, ..., n - 1}  (every edge from X lands in X u {s})
    """
    assert 1 <= d <= n - 2
    m = n - d          # |Q \ X|
    s_state = m - 1    # special state s
    # Assign outgoing edges from Q \ X (total k * m edges):
    # Each y in Y = {0..m-2} must receive EXACTLY k incoming edges from Q \ X;
    # the remaining k edges from Q \ X go arbitrarily into X u {s}.
    targets_from_nonX = []
    for y in range(m - 1):
        targets_from_nonX.extend([y] * k)
    for _ in range(k):
        targets_from_nonX.append(rng.randrange(s_state, n))
    rng.shuffle(targets_from_nonX)

    transitions = [[0] * n for _ in range(k)]
    idx = 0
    for a in range(k):
        for u in range(m):
            transitions[a][u] = targets_from_nonX[idx]
            idx += 1
        for x in range(m, n):
            transitions[a][x] = rng.randrange(s_state, n)
    return transitions, set(range(m, n)), s_state


def generate_general_sc_sync_dfa(n, k, rng):
    """Generate a random k-letter DFA on n states."""
    return [[rng.randrange(n) for _ in range(n)] for _ in range(k)]


# ---------------------------------------------------------------------------
# Verification Part 1: Claim 1 on real synchronizing DFAs
# ---------------------------------------------------------------------------

def verify_claim_1():
    print("[1/4] Verifying Claim 1 (Core-Ball, Subspace, Pair-Sep, Equality, Bottleneck-Trap)...")
    rng = random.Random(20261206)
    checked_automata = 0
    checked_subsets = 0
    trap_hits = 0
    eq_subspace_hits = 0
    ball_strict_improvements = 0

    # (a) General random synchronizing strongly connected DFAs with n in {4, 5, 6}, k in {2, 3}
    for n, k, target_count in [(4, 2, 40), (5, 2, 40), (6, 2, 25), (5, 3, 25)]:
        found = 0
        while found < target_count:
            trans = generate_general_sc_sync_dfa(n, k, rng)
            weights = [Fraction(1, k)] * k
            pi = solve_stationary(trans, weights)
            if pi is None:
                continue
            sync, _ = is_synchronizing_and_rt(trans)
            if not sync:
                continue
            # Check strong connectivity (Claim 1.1)
            dist = all_pairs_distances(trans)
            assert all(dist[u][v] < 10**8 for u in range(n) for v in range(n))
            found += 1
            checked_automata += 1
            stats = _check_all_subsets_claim1(trans, pi, dist, X=None, s_state=None)
            checked_subsets += stats[0]
            eq_subspace_hits += stats[1]
            ball_strict_improvements += stats[2]

    # (b) Real quasi-Eulerian DFAs of degrees d = 1, 2, 3 (both k = 2 and k = 3)
    for n, d, k, target_count in [
        (5, 1, 2, 30), (6, 1, 2, 20), (5, 2, 2, 40),
        (6, 2, 2, 30), (6, 2, 3, 20), (6, 3, 2, 25), (7, 2, 2, 15),
    ]:
        found = 0
        tries = 0
        while found < target_count and tries < 5000:
            tries += 1
            trans, X, s_state = generate_quasi_eulerian_dfa(n, d, k, rng)
            weights = [Fraction(1, k)] * k
            pi = solve_stationary(trans, weights)
            if pi is None:
                continue
            sync, rt = is_synchronizing_and_rt(trans)
            if not sync:
                continue
            # Verify pi is constant on Q \ X and cut-flow identity (Claim 3.1)!
            nonX = [q for q in range(n) if q not in X]
            c = pi[nonX[0]]
            pi_norm = [val / c for val in pi]
            assert all(pi_norm[q] == 1 for q in nonX)
            # Cut-flow: sum_{x in X} P_{x, s} pi_norm[x] == sum_{x in X} r_x == 1 - r_s <= 1
            lhs_flow = sum(
                Fraction(sum(1 for a in range(k) if trans[a][x] == s_state), k) * pi_norm[x]
                for x in X
            )
            rx_sum = sum(
                Fraction(sum(1 for u in nonX for a in range(k) if trans[a][u] == x), k)
                for x in X
            )
            rs = Fraction(sum(1 for u in nonX for a in range(k) if trans[a][u] == s_state), k)
            assert lhs_flow == rx_sum == 1 - rs <= 1
            # Also check actual rt <= (n-1)^2 on all generated examples
            assert rt <= (n - 1) ** 2

            dist = all_pairs_distances(trans)
            found += 1
            checked_automata += 1
            stats = _check_all_subsets_claim1(trans, pi_norm, dist, X=X, s_state=s_state)
            checked_subsets += stats[0]
            eq_subspace_hits += stats[1]
            ball_strict_improvements += stats[2]
            trap_hits += stats[3]

    print(f"    PASSED! Checked {checked_automata} synchronizing DFAs, {checked_subsets} subsets.")
    print(f"    (Bottleneck-Trap 1-step hits: {trap_hits}; Equality-subspace hits: {eq_subspace_hits}; "
          f"Ball < n-1 improvements: {ball_strict_improvements})")


def _check_all_subsets_claim1(trans, pi, dist, X=None, s_state=None):
    n = len(trans[0])
    full = (1 << n) - 1
    # Group all nonempty proper subsets by weight v = pi(S)
    levels = {}
    for mask in range(1, full):
        v = sum(pi[i] for i in range(n) if (mask >> i) & 1)
        levels.setdefault(v, []).append(mask)

    checked = 0
    eq_hits = 0
    ball_hits = 0
    trap_hits = 0

    for v, masks in levels.items():
        I_mask = full
        O_mask = full
        for m in masks:
            I_mask &= m
            O_mask &= full ^ m
        I_set = [i for i in range(n) if (I_mask >> i) & 1]
        O_set = [i for i in range(n) if (O_mask >> i) & 1]
        IO_size = len(I_set) + len(O_set)

        # Compute finest block partition on which all T in L(v) are constant
        sig = [tuple((m >> i) & 1 for m in masks) for i in range(n)]
        num_blocks = len(set(sig))

        # Check Bottleneck-Trap condition
        trap_applies = False
        if X is not None:
            X_mask = sum(1 << x for x in X)
            if (X_mask & (I_mask | O_mask)) == X_mask and (X_mask & I_mask) != 0 and (X_mask & O_mask) != 0:
                trap_applies = True

        # Distance between I(v) and O(v)
        pair_sep = None
        if I_set and O_set:
            d_IO = min(dist[u][w] for u in I_set for w in O_set)
            d_OI = min(dist[w][u] for u in I_set for w in O_set)
            pair_sep = min(d_IO, d_OI)

        for S_mask in masks:
            ell = shortest_weight_extending_length(trans, pi, S_mask)
            S_size = bin(S_mask).count("1")
            checked += 1

            # 1. Kari-Steinberg baseline
            assert ell <= n - 1
            # 2. Core-subspace bound
            if IO_size == n:
                assert ell == 1
            elif IO_size > 0:
                assert ell <= n - IO_size
            # 3. Mandatory-ball bound
            if I_set:
                assert ell <= S_size - len(I_set) + 1
                if S_size - len(I_set) + 1 < n - 1:
                    ball_hits += 1
            # 4. Forbidden-ball bound
            if O_set:
                assert ell <= n - S_size - len(O_set) + 1
                if n - S_size - len(O_set) + 1 < n - 1:
                    ball_hits += 1
            # 5. Pair-separation bound
            if pair_sep is not None:
                assert ell <= pair_sep
            # 6. Equality-subspace (block-partition) bound
            assert ell <= num_blocks - 1
            if num_blocks < n:
                eq_hits += 1
            # 7. Bottleneck-Trap 1-step Lemma
            if trap_applies:
                assert ell == 1
                trap_hits += 1

    return checked, eq_hits, ball_hits, trap_hits


# ---------------------------------------------------------------------------
# Verification Part 2: Claim 2 (d=1, generic d>=2, universal d>=2, bounded-B)
# ---------------------------------------------------------------------------

def core_ball_level_sum(n, alpha, quasi_eulerian=False):
    """Exact sum of Claim 1 upper bounds over all levels v >= max(1, max(alpha))."""
    d = len(alpha)
    m = n - d
    levels = {}
    for mask in range(1 << d):
        a_sum = sum(alpha[i] for i in range(d) if (mask >> i) & 1)
        for k in range(m + 1):
            if mask == 0 and k == 0:
                continue
            if mask == (1 << d) - 1 and k == m:
                continue
            v = k + a_sum
            levels.setdefault(v, []).append((k, mask))

    start_v = max([Fraction(1)] + list(alpha))
    total = 0
    for v, pairs in levels.items():
        if v < start_v:
            continue
        I_X = (1 << d) - 1
        O_X = (1 << d) - 1
        masks = set()
        for k, mask in pairs:
            I_X &= mask
            O_X &= ((1 << d) - 1) ^ mask
            masks.add(mask)
        I_size = bin(I_X).count("1")
        O_size = bin(O_X).count("1")
        if all(k == 0 for k, _ in pairs):
            O_size += m
        if all(k == m for k, _ in pairs):
            I_size += m
        max_S = max(k + bin(mask).count("1") for k, mask in pairs)
        min_S = min(k + bin(mask).count("1") for k, mask in pairs)

        b = n - 1
        if I_size + O_size == n:
            b = 1
        elif I_size + O_size > 0:
            b = min(b, n - (I_size + O_size))
        if I_size > 0:
            b = min(b, max_S - I_size + 1)
        if O_size > 0:
            b = min(b, n - min_S - O_size + 1)
        # Block-partition bound for two equal coordinates in X (e.g. masks subset {0, 3})
        if d == 2 and masks.issubset({0, 3}):
            b = min(b, n - 2)
        if quasi_eulerian and (I_X | O_X) == (1 << d) - 1 and I_X != 0 and O_X != 0:
            b = 1
        total += b
    return total


def verify_claim_2():
    print("[2/4] Verifying Claim 2 (d=1, generic d>=2, universal d>=2, bounded-weight 2^d/3+1, tightness)...")
    # 2.1: d = 1 exact bounds (including alpha_1 > n - 1 => <= n(n-1)/2)
    for n in range(2, 30):
        for alpha_val in [
            Fraction(1, 3), Fraction(2, 3), Fraction(1), Fraction(4, 3),
            Fraction(2), Fraction(5, 2), Fraction(n - 1), Fraction(n - 1) + Fraction(1, 5),
            Fraction(n), Fraction(2 * n, 1) + Fraction(1, 7),
        ]:
            val = core_ball_level_sum(n, (alpha_val,), quasi_eulerian=False)
            # For alpha_1 < 1, starting at a 2-state preimage q_0 a^-1 (cost 1) skips weight 1 (cost n-1)
            if alpha_val < 1:
                eff = 1 + val - (n - 1)
            else:
                eff = val
            assert eff <= (n - 1) ** 2, (n, alpha_val, eff)
            if alpha_val > n - 1:
                assert eff <= n * (n - 1) // 2, (n, alpha_val, eff)

    # 2.2 & 2.3 & 2.4: General d >= 2
    rng = random.Random(999)
    for d in range(2, 6):
        # Generic non-colliding weights (primes in denominators)
        primes = [7, 11, 13, 17, 19][:d]
        alp_gen = tuple(Fraction(1, p) for p in primes)
        for n in range(d + 1, 25):
            m = n - d
            g_val = core_ball_level_sum(n, alp_gen, quasi_eulerian=False)
            g_bound = m * (m + 1) + ((1 << d) - 2) * (((m + 2) ** 2) // 4) - min(d, m)
            assert g_val <= g_bound, (d, n, g_val, g_bound)

            q_val = core_ball_level_sum(n, alp_gen, quasi_eulerian=True)
            q_bound = (m + 1) * (m + (1 << d) - 2)
            assert q_val <= q_bound, (d, n, q_val, q_bound)

        # Universal bound (2^(d-1) + 1/4)(n - d + 1)(n - 1) & bounded-weight (2^d/3 + 1) bound
        for n in [d + 1, d + 4, d + 10, 22]:
            m = n - d
            univ_bound = (Fraction(1 << (d - 1)) + Fraction(1, 4)) * (m + 1) * (n - 1)
            for _ in range(40):
                den = rng.choice([1, 2, 3, 4, 5, 6, 7, 11, 15, 21])
                alp = tuple(
                    Fraction(rng.randint(1, 2 * den), den) + rng.choice([0, 0, 1, 3, 8])
                    for _ in range(d)
                )
                val = core_ball_level_sum(n, alp, quasi_eulerian=False)
                assert val <= univ_bound, (d, n, alp, val, univ_bound)
                B = int(sum(alp))  # floor(alpha(X))
                b_bound = (
                    (Fraction(1 << d, 3) + 1) * m * (n - 1)
                    + Fraction(1 << (d - 1)) * (B + 1 + Fraction(d, 2)) * (n - 1)
                )
                assert val <= b_bound, (d, n, alp, val, b_bound)

    # 2.4 Tightness witness: Jacobsthal M_d = (2^d - (-1)^d) // 3, alpha_i = (2^(i-1) mod M_d) / M_d
    # Check that ALL M_d residue classes are FULL (I = O = empty) for d = 4..10!
    for d in range(4, 11):
        M = ((1 << d) - (-1 if d % 2 else 1)) // 3
        residues = [(1 << i) % M for i in range(d)]
        classes = {}
        for mask in range(1 << d):
            r = sum(residues[i] for i in range(d) if (mask >> i) & 1) % M
            classes.setdefault(r, []).append(mask)
        assert len(classes) == M
        full_mask = (1 << d) - 1
        full_classes = 0
        for r, masks in classes.items():
            I_X = full_mask
            O_X = full_mask
            for mask in masks:
                I_X &= mask
                O_X &= full_mask ^ mask
            if I_X == 0 and O_X == 0:
                full_classes += 1
        assert full_classes == M, f"d={d}: expected all {M} classes full, got {full_classes}"

    print("    PASSED! All Claim 2 formulas and Jacobsthal tightness witnesses (d=4..10) verified.")


# ---------------------------------------------------------------------------
# Verification Part 3: Claim 3 (d=2 unconditional 29/14*(n-1)^2 & exact (n-1)^2)
# ---------------------------------------------------------------------------

def verify_claim_3():
    print("[3/4] Verifying Claim 3 (d=2 all 6 patterns <= 29/14*(n-1)^2 and exact (n-1)^2 QE regimes)...")
    # Check unconditional 29/14*(n-1)^2 across all 6 collision patterns for n = 3..45
    for n in range(3, 46):
        m = n - 2
        bound_29_14 = Fraction(29, 14) * (n - 1) ** 2
        # Pattern 0 (non-colliding)
        for a1, a2 in [(Fraction(1, 7), Fraction(1, 11)), (Fraction(10, 7), Fraction(15, 11)),
                       (Fraction(m) + Fraction(1, 7), Fraction(m) + Fraction(1, 11))]:
            assert core_ball_level_sum(n, (a1, a2), False) <= bound_29_14
            # Quasi-Eulerian exact (n-1)^2 check!
            qe = core_ball_level_sum(n, (a1, a2), True)
            if max(a1, a2) > 1:
                assert qe <= (n - 1) ** 2, (n, a1, a2, qe)
            else:
                # 1-step jump from {s} skips weight 1 (cost n - 2) at cost 1!
                assert 1 + qe - (n - 2) <= (n - 1) ** 2, (n, a1, a2, qe)

        # Pattern 1 (both integer)
        for a1 in [1, 2, max(1, m // 2), m + 1]:
            for a2 in [a1, a1 + 1, m + 2]:
                assert core_ball_level_sum(n, (Fraction(a1), Fraction(a2)), False) <= bound_29_14

        # Pattern 2 (one integer, one non-integer)
        for a_int in [1, 2, max(1, m // 2), m, m + 2]:
            for b in [0, 1, max(0, m // 2 - 1), m]:
                val = core_ball_level_sum(n, (Fraction(a_int), Fraction(b) + Fraction(1, 3)), False)
                assert val <= 2 * (n - 1) ** 2 <= bound_29_14

        # Pattern 3 (r1 = r2 not in {0, 1/2})
        for shift in [0, 1, max(1, m // 2), m + 1]:
            val = core_ball_level_sum(n, (Fraction(1, 3), Fraction(1, 3) + shift), False)
            assert val <= (2 * n - 3) * (n - 1) < bound_29_14

        # Pattern 4 (r1 + r2 = 1, r1 not in {0, 1/2})
        for M in [1, 2, max(1, m // 2), m + 1]:
            a1 = Fraction(1, 3)
            a2 = Fraction(M) - a1
            val = core_ball_level_sum(n, (a1, a2), False)
            assert val <= bound_29_14
            if M in (1, 2):
                qe = core_ball_level_sum(n, (a1, a2), True)
                assert qe <= (n - 1) ** 2, (n, M, qe)

        # Pattern 5 (r1 = r2 = 1/2)
        for a1 in [0, 1, max(0, m // 7), max(0, m // 4), max(0, m // 2)]:
            for a2 in [a1, a1 + 1, min(m + 1, a1 + max(1, m // 3))]:
                val = core_ball_level_sum(n, (Fraction(2 * a1 + 1, 2), Fraction(2 * a2 + 1, 2)), False)
                assert val <= bound_29_14, (n, a1, a2, val, float(bound_29_14))

    print("    PASSED! All 6 patterns of d=2 satisfy <= 29/14*(n-1)^2 and exact QE (n-1)^2 regimes.")


# ---------------------------------------------------------------------------
# Verification Part 4: Claim 4 (17 binary degree-2 QE configs, 12 vs 5 split)
# ---------------------------------------------------------------------------

def verify_claim_4():
    print("[4/4] Verifying Claim 4 (17 binary degree-2 QE configs: 12 1-step vs 5 parity-bipartite)...")
    maps = list(product([0, 1, 2], repeat=2))

    def swap_state(f):
        return (1 - f[1] if f[1] < 2 else 2, 1 - f[0] if f[0] < 2 else 2)

    def canon(fa, fb):
        return min([
            (fa, fb), (fb, fa),
            (swap_state(fa), swap_state(fb)),
            (swap_state(fb), swap_state(fa)),
        ])

    def can_reach_s(fa, fb):
        reach = {2}
        changed = True
        while changed:
            changed = False
            for x in (0, 1):
                if x not in reach and (fa[x] in reach or fb[x] in reach):
                    reach.add(x)
                    changed = True
        return reach == {0, 1, 2}

    sc_configs = sorted(set(canon(fa, fb) for fa in maps for fb in maps if can_reach_s(fa, fb)))
    assert len(sc_configs) == 17

    one_step_configs = []
    persistent_configs = []
    for fa, fb in sc_configs:
        # Check if there exists T in {{0}, {0,2}, {1}, {1,2}} with |f^-1(T)| == 1 for both f in {fa, fb}
        persists = any(
            all(sum(1 for x in (0, 1) if f[x] in T) == 1 for f in (fa, fb))
            for T in ({0}, {0, 2}, {1}, {1, 2})
        )
        if persists:
            persistent_configs.append((fa, fb))
        else:
            one_step_configs.append((fa, fb))

    assert len(one_step_configs) == 12
    assert len(persistent_configs) == 5

    expected_chi = {
        ((0, 1), (1, 2)): lambda w: w.count("b") % 2,
        ((0, 2), (1, 0)): lambda w: w.count("b") % 2,
        ((0, 2), (2, 0)): lambda w: w.count("b") % 2,
        ((1, 0), (1, 2)): lambda w: len(w) % 2,
        ((1, 2), (1, 2)): lambda w: len(w) % 2,
    }
    assert set(persistent_configs) == set(expected_chi.keys())

    # Verify exact parity homomorphism chi(w) for all words of length <= 5
    for (fa, fb), chi_fn in expected_chi.items():
        def step_sym(st, letter):
            f = fa if letter == "a" else fb
            if st in (0, 1):
                nxt = f[st]
                return nxt if nxt in (0, 1) else ("s", "")
            return ("s", st[1] + letter)

        L = 6
        words = [""]
        for length in range(L):
            words += [w + c for w in words if len(w) == length for c in "ab"]
        sym_map = {"": (0, 1)}
        for w in words:
            if w == "":
                continue
            p0, p1 = sym_map[w[:-1]]
            sym_map[w] = (step_sym(p0, w[-1]), step_sym(p1, w[-1]))
        adj = {}
        for u, v in sym_map.values():
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        color = {0: 0}
        stack = [0]
        while stack:
            cur = stack.pop()
            for nb in adj[cur]:
                if nb not in color:
                    color[nb] = 1 - color[cur]
                    stack.append(nb)
                else:
                    assert color[nb] == 1 - color[cur]
        s_base = color[("s", "")]
        # Verify EVERY word w of length <= L - 2 is constrained and matches chi_fn(w)
        for w in words:
            if len(w) <= L - 2:
                assert ("s", w) in color
                assert (color[("s", w)] ^ s_base) == chi_fn(w)

    # Verify sign-independent alternating ball bound sum for the two |w|%2 configs
    for n in range(3, 60):
        m = n - 2
        s_ends = m * (m + 1)
        s_mid = sum(min(2 * k + 4, 2 * n - 2 * k, n - 1) for k in range(m + 1))
        assert s_ends + s_mid <= (3 * n * n) // 2 + n, (n, s_ends + s_mid)

    print("    PASSED! 17 configs = 12 (1-step => rt <= (n-1)^2) + 5 (exact parity homomorphism chi).")


if __name__ == "__main__":
    verify_claim_1()
    verify_claim_2()
    verify_claim_3()
    verify_claim_4()
    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0.")
    sys.exit(0)
