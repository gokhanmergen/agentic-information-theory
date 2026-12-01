import random, sys
n, r, cnt, seed = map(int, sys.argv[1:5])
random.seed(seed)
def rank(cols):
    b = {}
    rk = 0
    for v in cols:
        while v:
            t = v.bit_length()-1
            if t in b: v ^= b[t]
            else: b[t] = v; rk += 1; break
    return rk
for c in range(cnt):
    while True:
        cols = [random.randrange(1, 1<<r) for _ in range(n)]
        if rank(cols) == r: break
    print(f"rnd{c} {n} {r} " + " ".join(map(str, cols)) + " 0")
