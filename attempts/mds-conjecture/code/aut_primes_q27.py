"""Which primes can divide the order of the stabilizer of a hypothetical 29-arc in
PG(k-1, 27), 12 <= k <= 17 (the smallest band left open by Fan, arXiv:2610.03740)?
|PGammaL(k,27)| = 3 * 27^{k(k-1)/2} * prod_{i=2..k} (27^i - 1).  A prime l != 3 divides it iff
ord_l(27) <= k.  The stabilizer acts faithfully on the 29 arc points (Lemma in the attempt),
so it also embeds in S_29: l <= 29.  For each admissible l we list the orbit types
29 = a*l + f of an element of order l (f = number of fixed arc points), and keep those with
f <= k (an element fixing k+1 arc points, a projective frame, is linear-trivial)."""


def primerange(a, b):
    return [n for n in range(max(a, 2), b) if all(n % d for d in range(2, int(n ** 0.5) + 1))]


def n_order(a, m):
    x, k = a % m, 1
    while x != 1:
        x, k = x * a % m, k + 1
    return k

Q = 27
for k in range(12, 18):
    out = []
    for l in primerange(2, 30):
        if l == 3:
            ok = True  # Sylow-3: unipotent elements and the field automorphism (order 3)
        else:
            ok = n_order(Q, l) <= k
        if not ok:
            continue
        types = [(a, 29 - a * l) for a in range(1, 29 // l + 1) if 29 - a * l <= k]
        out.append(f"l={l}(ord27={'-' if l == 3 else n_order(Q, l)}): {types}")
    print(f"k={k}: " + "; ".join(out))
print("ord_29(27) =", n_order(27, 29), "-> no element of order 29 in PGammaL(k,27) for k < 28")
