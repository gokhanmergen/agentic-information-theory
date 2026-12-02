"""Kill-Switch Test 2 (co-degree audit of H_{3,n}[B]) for
hypotheses/hypergraph-turan-container-zero-error-list-capacity.md.

For each test set B in [3]^n we compute exactly (via ./codegree):
  v = |B|, e = #edges (3-subsets with no rainbow coordinate), Delta1, Delta2,
and the Balogh-Morris-Samotij (BMS) parameters for a 3-uniform hypergraph with c = 1:
  BMS needs  Delta_l <= c tau^{l-1} e/v  (l = 1,2,3; Delta_3 = 1), so
  tau* = max(Delta2 * v/e, sqrt(v/e)),  irregularity = Delta1 * v / e  (must be O(1)).
tau* * v is the container 'fingerprint size' scale.  We compare it with v and with (3/2)^n.

usage: python codegree_audit.py nmin nmax seed   (needs ./codegree compiled from codegree.cpp)
"""
import itertools, math, subprocess, sys, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def enc(w):
    return sum(int(d) * 3 ** i for i, d in enumerate(w))


def cube(S):  # S = list of allowed-symbol sets per coordinate
    return {enc(w) for w in itertools.product(*S)}


def run(n, B):
    B = sorted(B)
    inp = f"{n} {len(B)}\n" + " ".join(map(str, B)) + "\n"
    out = subprocess.run([os.path.join(HERE, "codegree")], input=inp, capture_output=True, text=True, check=True).stdout
    v, e, D1, D2 = map(int, out.split())
    return v, e, D1, D2


def report(name, n, B):
    v, e, D1, D2 = run(n, B)
    if e == 0:
        print(f"n={n:2d} {name:28s} v={v:6d} e=0 (independent set)")
        return
    tau = max(D2 * v / e, math.sqrt(v / e))
    print(f"n={n:2d} {name:28s} v={v:6d} e={e:12d} D1={D1:9d} D2={D2:6d} "
          f"irreg={D1*v/e:7.3f} tau*={tau:9.3e} tau*v={tau*v:9.2f} tau*v/1.5^n={tau*v/1.5**n:7.3f} D2/v={D2/v:6.3f}")


def main():
    nmin, nmax, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed)
    for n in range(nmin, nmax + 1):
        Q01 = cube([{0, 1}] * n); Q12 = cube([{1, 2}] * n); Q02 = cube([{0, 2}] * n)
        report("Q01", n, Q01)
        report("Q01 u Q12", n, Q01 | Q12)
        report("Q01 u Q12 u Q02", n, Q01 | Q12 | Q02)
        # union of 4 random 2-symbol subcubes
        U = set()
        for _ in range(4):
            U |= cube([set(rng.choice(3, 2, replace=False).tolist()) for _ in range(n)])
        report("4 random 2-subcubes", n, U)
        # Hamming ball around 0 with volume closest to 1.5^n (and >= 3)
        vols = [sum(math.comb(n, j) * 2 ** j for j in range(r + 1)) for r in range(n + 1)]
        r = min(range(n + 1), key=lambda r: abs(math.log(vols[r]) - n * math.log(1.5)))
        ball = {enc(w) for w in itertools.product(range(3), repeat=n) if sum(1 for d in w if d) <= r}
        report(f"Hamming ball r={r}", n, ball)
        # random sets of size round(1.5^n) and round(2*1.5^n), and of rate log2(2) (size 2^n)
        for mult, lab in ((1.5 ** n, "random |B|=1.5^n"), (2 ** n, "random |B|=2^n")):
            sz = max(3, round(mult))
            if sz <= 3 ** n:
                report(lab, n, set(rng.choice(3 ** n, sz, replace=False).tolist()))
        if n <= 7:
            report("full [3]^n", n, set(range(3 ** n)))


if __name__ == "__main__":
    main()
