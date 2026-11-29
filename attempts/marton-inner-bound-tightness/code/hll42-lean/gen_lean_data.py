#!/usr/bin/env python3
"""Generate the data modules of the Lean proof of HLL42 (HLL eq. (42), two-letter lower bound).

Writes, under attempts/marton-inner-bound-tightness/lean/HLL/:
  BaseTable.lean     -- HLL's Appendix-A law P* (exact rationals) as Lean tables
  BaseNumerics.lean  -- entropy certificates for the ten marginals of P* that occur in the
                        Marton quantities of T^{(x)2}, closed by `decide +kernel`

Inputs (no transcription here):
  * ../hll_check.py : HLL (14), (15) channel matrices, the Appendix-A table, and mu (the
    transcription cross-checked earlier, see ../../2026-11-27-claude-opus-5-5-lifting-verification.md)

Certificate.  For an atom of mass p > 0 we pick q = 2^a 3^b 5^c 7^d with |p/q - 1| small and use
  -p ln p >= -p ln q + p - p^2/q     (lower bound; from ln(p/q) <= p/q - 1)
  -p ln p <= -p ln q + q - p         (upper bound; from ln(q/p) <= q/p - 1)
Both are exact inequalities for every q > 0; the choice of q only affects tightness.  Summing gives
  ln2 * H(D) >= R_lo - (C2 ln2 + C3 ln3 + C5 ln5 + C7 ln7),
  ln2 * H(D) <= R_hi - (C2 ln2 + C3 ln3 + C5 ln5 + C7 ln7),
with R_lo = sum(p - p^2/q), R_hi = sum_{p>0}(q - p), Cj = sum p * e_j  -- exact rationals, which
the Lean file re-computes in the kernel (`decide +kernel`) from the same tables.

Usage:  python3 -I gen_lean_data.py   (pure Python 3, fractions + math only; < 10 s)
"""
import bisect
import math
import os
import re
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "hll_check.py")
OUT = os.path.join(HERE, "..", "..", "lean", "HLL")

src = open(SRC, encoding="utf-8").read()
ns = {}
exec(src[src.index("TY = [["):src.index("TABLE = [")], ns)  # constants only (our own file)
TY = [[Fr(x) for x in r] for r in ns["TY"]]
TZ = [[Fr(x) for x in r] for r in ns["TZ"]]
PSTAR = [Fr(x) for x in ns["PSTAR"]]
MU = Fr(ns["MU"])
rows = []
for line in src.splitlines():
    m = re.match(r'^\s*\((\d), (\d), (\d), (\d), "(\d)(\d)", (\d+)\),', line)
    if m:
        rows.append(tuple(int(m.group(i)) for i in range(1, 8)))
assert len(rows) == 51

# ---------------------------------------------------------------- the law, w = 2q + wc
TAB = {}
FX = {}
for (q, wc, u, v, x1, x2, n) in rows:
    w = 2 * q + wc
    assert (w, u, v) not in TAB
    TAB[(w, u, v)] = (MU if q == 0 else 1 - MU) * Fr(n, 10**12)
    FX[(w, u, v)] = (x1, x2)
for w in range(4):
    for u in range(4):
        for v in range(4):
            TAB.setdefault((w, u, v), Fr(0))
            FX.setdefault((w, u, v), (0, 0))
assert sum(TAB.values()) == 1
for l in range(2):
    assert [sum(TAB[k] for k in TAB if FX[k][l] == x) for x in range(3)] == PSTAR
DEN = 10**32
for k, p in TAB.items():
    assert (p * DEN).denominator == 1

W4 = range(4)
TRIPLES = [(w, u, v) for w in W4 for u in W4 for v in W4]


def vlaw(phi, b):
    return sum((TAB[t] for t in TRIPLES if phi(t) == b), Fr(0))


def vout(T, phi, b, y):
    s = Fr(0)
    for t in TRIPLES:
        if phi(t) == b:
            x1, x2 = FX[t]
            s += TAB[t] * (T[x1][y[0]] * T[x2][y[1]])
    return s


Y2 = [(a, b) for a in range(3) for b in range(3)]
# canonical distributions: name -> (list of (index, p)), Lean index type, Lean pmf function
DISTS = {}
DISTS["W"] = [((w,), vlaw(lambda t: t[0], w)) for w in W4]
DISTS["UW"] = [((u, w), vlaw(lambda t: (t[1], t[0]), (u, w))) for u in W4 for w in W4]
DISTS["VW"] = [((v, w), vlaw(lambda t: (t[2], t[0]), (v, w))) for v in W4 for w in W4]
DISTS["UVW"] = [((u, v, w), vlaw(lambda t: (t[1], t[2], t[0]), (u, v, w)))
                for u in W4 for v in W4 for w in W4]
DISTS["Y"] = [(y, vout(TY, lambda t: 0, 0, y)) for y in Y2]
DISTS["Z"] = [(y, vout(TZ, lambda t: 0, 0, y)) for y in Y2]
DISTS["WY"] = [((w,) + y, vout(TY, lambda t: t[0], w, y)) for w in W4 for y in Y2]
DISTS["WZ"] = [((w,) + y, vout(TZ, lambda t: t[0], w, y)) for w in W4 for y in Y2]
DISTS["UWY"] = [((u, w) + y, vout(TY, lambda t: (t[1], t[0]), (u, w), y))
                for u in W4 for w in W4 for y in Y2]
DISTS["VWZ"] = [((v, w) + y, vout(TZ, lambda t: (t[2], t[0]), (v, w), y))
                for v in W4 for w in W4 for y in Y2]
for k, D in DISTS.items():
    assert sum(p for _, p in D) == 1, k

# ---------------------------------------------------------------- q = 2^a 3^b 5^c 7^d
LN = [math.log(2), math.log(3), math.log(5), math.log(7)]
EB = 12
GRID = []
for a in range(-70, 71):
    for b in range(-EB, EB + 1):
        for c in range(-EB, EB + 1):
            for d in range(-EB, EB + 1):
                val = a * LN[0] + b * LN[1] + c * LN[2] + d * LN[3]
                if -40 < val < 0.1:
                    GRID.append((val, (a, b, c, d)))
GRID.sort()
KEYS = [g[0] for g in GRID]


def best_exp(p):
    lp = math.log(p)
    i = bisect.bisect_left(KEYS, lp)
    cands = GRID[max(0, i - 4):i + 4]
    return min(cands, key=lambda g: (abs(g[0] - lp), sum(map(abs, g[1]))))[1]


def qof(e):
    a, b, c, d = e
    return Fr(2) ** a * Fr(3) ** b * Fr(5) ** c * Fr(7) ** d


# prime-log enclosures proved in HLL/LogBounds.lean
LB = [(Fr("0.693147180559945309"), Fr("0.693147180559945310")),
      (Fr("1.098612288668109691"), Fr("1.098612288668109692")),
      (Fr("1.609437912434100374"), Fr("1.609437912434100375")),
      (Fr("1.945910149055313305"), Fr("1.945910149055313306"))]

CERT = {}
for k, D in DISTS.items():
    exps = []
    Rlo = Fr(0)
    Rhi = Fr(0)
    C = [Fr(0)] * 4
    maxx = 0.0
    for idx, p in D:
        e = best_exp(float(p)) if p > 0 else (0, 0, 0, 0)
        q = qof(e)
        exps.append((idx, e))
        Rlo += p - p * p / q
        if p != 0:
            Rhi += q - p
            maxx = max(maxx, abs(float(p / q) - 1))
        for j in range(4):
            C[j] += p * e[j]
    # -sum Cj Lj : lower bound uses the endpoint minimising, upper the one maximising
    lo = Rlo - sum(C[j] * (LB[j][1] if C[j] > 0 else LB[j][0]) for j in range(4))
    hi = Rhi - sum(C[j] * (LB[j][0] if C[j] > 0 else LB[j][1]) for j in range(4))
    Hn = -sum(float(p) * math.log(float(p)) for _, p in D if p > 0)
    CERT[k] = dict(exps=exps, Rlo=Rlo, Rhi=Rhi, C=C, lo=lo, hi=hi)
    print(f"{k:4s} atoms={len(D):3d} max|x|={maxx:.2e}  H={Hn:.15f}  lo={float(lo):.15f} "
          f"hi={float(hi):.15f}  width={float(hi - lo):.2e}")


def floor_dec(x, digits=15):
    s = Fr(math.floor(x * 10**digits), 10**digits)
    assert s <= x
    return s


def ceil_dec(x, digits=15):
    s = Fr(math.ceil(x * 10**digits), 10**digits)
    assert s >= x
    return s


def frac_lit(x):
    x = Fr(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)"
    return f"(({x.numerator} : ℚ) / {x.denominator})"


def stmt_lit(x):
    """A rational as a real literal `((n / d : ℚ) : ℝ)` (the cast of one rational)."""
    x = Fr(x)
    return f"(({x.numerator} / {x.denominator} : ℚ) : ℝ)"


def dec_lit(x):
    """Decimal literal of a rational with power-of-ten denominator."""
    x = Fr(x)
    d = x.denominator
    k = 0
    while 10**k % d:
        k += 1
        assert k < 40
    n = x.numerator * (10**k // d)
    sgn = "-" if n < 0 else ""
    n = abs(n)
    s = str(n).rjust(k + 1, "0")
    return f"{sgn}{s[:-k]}.{s[-k:]}" if k else f"{sgn}{s}"


# ---------------------------------------------------------------- final arithmetic (nats)
LAM = Fr(99999977198527428838942, 10**23)
D0 = Fr(20970790337007940, 10**23)
D1 = Fr(1830682234153118, 10**23)
credit = 2 * (D0 * PSTAR[0] + D1 * PSTAR[1])
lo = {k: floor_dec(CERT[k]["lo"]) for k in CERT}
hi = {k: ceil_dec(CERT[k]["hi"]) for k in CERT}
a_lo = lo["W"] + lo["Y"] - hi["WY"]
b_lo = lo["W"] + lo["Z"] - hi["WZ"]
c_lo = lo["UW"] + lo["WY"] - hi["UWY"] - hi["W"]
d_lo = lo["VW"] + lo["WZ"] - hi["VWZ"] - hi["W"]
e_hi = hi["UW"] + hi["VW"] - lo["UVW"] - lo["W"]
final = LAM**2 * (min(a_lo, b_lo) + c_lo + d_lo) + 2 * 10**6 * LB[0][0] * credit - e_hi
print("credit (exact) =", credit, float(credit))
print("final lower bound (nats) =", float(final), " needed 0.6016855, slack", float(final - Fr("0.6016855")))
assert final > Fr("0.6016855")

# ---------------------------------------------------------------- Lean output
def vec(entries):
    return "![" + ", ".join(entries) + "]"


def fin(i, n):
    return f"({i} : Fin {n})"


tab_lean = vec([vec([vec([frac_lit(TAB[(w, u, v)]) for v in W4]) for u in W4]) for w in W4])
fx_lean = vec([vec([vec([f"({fin(FX[(w, u, v)][0], 3)}, {fin(FX[(w, u, v)][1], 3)})"
                         for v in W4]) for u in W4]) for w in W4])

with open(os.path.join(OUT, "BaseTable.lean"), "w", encoding="utf-8") as f:
    f.write(f"""import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# HLL's Appendix-A two-letter law `P*` as exact tables (generated)

Generated by `attempts/marton-inner-bound-tightness/code/hll42-lean/gen_lean_data.py` from the
Appendix-A table in `code/hll_check.py`. The common auxiliary is `W = (Q, W_c)`, encoded as
`w = 2 Q + W_c ∈ Fin 4`; `U, V ∈ Fin 4`. `hllTabQ w u v = P*(w, u, v)` is `μ · n / 10¹²` for the
rows with `Q = 0` and `(1 - μ) · n / 10¹²` for `Q = 1` (`μ = {MU}`), and `0` for the 13 triples
absent from the table; `hllFXQ w u v = (x₁, x₂)` is the input pair of the row (`(0, 0)` when
absent). Both coordinate marginals equal `p*` (HLL (16)) exactly.
-/

namespace InfoTheory.HLL

/-- Appendix-A law `P*(w, u, v)` (generated). -/
def hllTabQ : Fin 4 → Fin 4 → Fin 4 → ℚ :=
  {tab_lean}

/-- Appendix-A input pair `(x₁, x₂)` as a function of `(w, u, v)` (generated). -/
def hllFXQ : Fin 4 → Fin 4 → Fin 4 → Fin 3 × Fin 3 :=
  {fx_lean}

end InfoTheory.HLL
""")


def ex_table(k):
    """Lean function giving the exponent quadruple of each atom of distribution k."""
    exps = dict(CERT[k]["exps"])
    def tup(e):
        return "(" + ", ".join(f"({x} : ℤ)" for x in e) + ")"
    if k == "W":
        return "fun t => " + vec([tup(exps[(w,)]) for w in W4]) + " t"
    if k in ("UW", "VW"):
        return "fun t => " + vec([vec([tup(exps[(a, w)]) for w in W4]) for a in W4]) + " t.1 t.2"
    if k == "UVW":
        return ("fun t => " + vec([vec([vec([tup(exps[(u, v, w)]) for w in W4]) for v in W4])
                                   for u in W4]) + " t.1 t.2.1 t.2.2")
    if k in ("Y", "Z"):
        return "fun t => " + vec([vec([tup(exps[(a, b)]) for b in range(3)]) for a in range(3)]) + \
            " (t.2 0) (t.2 1)"
    if k in ("WY", "WZ"):
        return "fun t => " + vec([vec([vec([tup(exps[(w, a, b)]) for b in range(3)])
                                       for a in range(3)]) for w in W4]) + " t.1 (t.2 0) (t.2 1)"
    if k in ("UWY", "VWZ"):
        return "fun t => " + vec([vec([vec([vec([tup(exps[(u, w, a, b)]) for b in range(3)])
                                            for a in range(3)]) for w in W4]) for u in W4]) + \
            " t.1.1 t.1.2 (t.2 0) (t.2 1)"
    raise KeyError(k)


# Lean names of the distributions, their pmf function, and which bounds are needed
SPEC = {
    "W":   ("hllPstar.map (fun a => a.1)", "fun t => vLaw (fun a => a.1) t", "Fin 4",
            "pmf_vLaw (fun a => a.1)"),
    "UW":  ("hllPstar.map (fun a => (a.2.1, a.1))", "fun t => vLaw (fun a => (a.2.1, a.1)) t",
            "Fin 4 × Fin 4", "pmf_vLaw (fun a => (a.2.1, a.1))"),
    "VW":  ("hllPstar.map (fun a => (a.2.2.1, a.1))", "fun t => vLaw (fun a => (a.2.2.1, a.1)) t",
            "Fin 4 × Fin 4", "pmf_vLaw (fun a => (a.2.2.1, a.1))"),
    "UVW": ("hllPstar.map (fun a => (a.2.1, a.2.2.1, a.1))",
            "fun t => vLaw (fun a => (a.2.1, a.2.2.1, a.1)) t", "Fin 4 × Fin 4 × Fin 4",
            "pmf_vLaw (fun a => (a.2.1, a.2.2.1, a.1))"),
    "Y":   ("hllJ.map (fun z => ((), z.2.1))", "fun t => vY (fun _ => ()) t.1 t.2",
            "Unit × (Fin 2 → Fin 3)", "fun t => pmf_vY (fun _ => ()) t.1 t.2"),
    "Z":   ("hllJ.map (fun z => ((), z.2.2))", "fun t => vZ (fun _ => ()) t.1 t.2",
            "Unit × (Fin 2 → Fin 3)", "fun t => pmf_vZ (fun _ => ()) t.1 t.2"),
    "WY":  ("hllJ.map (fun z => (z.1.1, z.2.1))", "fun t => vY (fun a => a.1) t.1 t.2",
            "Fin 4 × (Fin 2 → Fin 3)", "fun t => pmf_vY (fun a => a.1) t.1 t.2"),
    "WZ":  ("hllJ.map (fun z => (z.1.1, z.2.2))", "fun t => vZ (fun a => a.1) t.1 t.2",
            "Fin 4 × (Fin 2 → Fin 3)", "fun t => pmf_vZ (fun a => a.1) t.1 t.2"),
    "UWY": ("hllJ.map (fun z => ((z.1.2.1, z.1.1), z.2.1))",
            "fun t => vY (fun a => (a.2.1, a.1)) t.1 t.2", "(Fin 4 × Fin 4) × (Fin 2 → Fin 3)",
            "fun t => pmf_vY (fun a => (a.2.1, a.1)) t.1 t.2"),
    "VWZ": ("hllJ.map (fun z => ((z.1.2.2.1, z.1.1), z.2.2))",
            "fun t => vZ (fun a => (a.2.2.1, a.1)) t.1 t.2", "(Fin 4 × Fin 4) × (Fin 2 → Fin 3)",
            "fun t => pmf_vZ (fun a => (a.2.2.1, a.1)) t.1 t.2"),
}
NEED = {"W": "lh", "UW": "lh", "VW": "lh", "UVW": "l", "Y": "l", "Z": "l", "WY": "lh",
        "WZ": "lh", "UWY": "h", "VWZ": "h"}

parts = []
for k, (dist, vf, ty, hv) in SPEC.items():
    c = CERT[k]
    if hv.startswith("fun t => "):
        lemma, phi = hv[len("fun t => "):].split(" (", 1)
        phi = "(" + phi.rsplit(" t.1 t.2", 1)[0]
        vname = "vY" if lemma == "pmf_vY" else "vZ"
        parts.append(f"""
theorem pmf{k} (t : {ty}) : ({dist}).pmf t = ({vname} {phi} t.1 t.2 : ℝ) := by
  rcases t with ⟨b, y⟩
  exact {lemma} {phi} b y
""")
        hv = f"pmf{k}"
    parts.append(f"""
/-! #### `{k}` -/

/-- Exponents `(a, b, c, d)` of `q = 2ᵃ 3ᵇ 5ᶜ 7ᵈ` for the atoms of `{k}` (generated). -/
def ex{k} : {ty} → ℤ × ℤ × ℤ × ℤ :=
  {ex_table(k)}

set_option maxRecDepth 100000 in
theorem cert{k}_C : certC ({vf}) ex{k} =
    ({frac_lit(c['C'][0])}, {frac_lit(c['C'][1])}, {frac_lit(c['C'][2])}, {frac_lit(c['C'][3])}) := by
  decide +kernel
""")
    if "l" in NEED[k]:
        parts.append(f"""
set_option maxRecDepth 100000 in
theorem cert{k}_Rlo : certRlo ({vf}) ex{k} = {frac_lit(c['Rlo'])} := by
  decide +kernel

theorem ent{k}_lo : {stmt_lit(lo[k])} ≤ Real.log 2 * shannonEntropy ({dist}) :=
  ent_lo_of_cert _ _ ({hv}) _ _ _ _ _ _ _ cert{k}_Rlo cert{k}_C (by decide +kernel)
""")
    if "h" in NEED[k]:
        parts.append(f"""
set_option maxRecDepth 100000 in
theorem cert{k}_Rhi : certRhi ({vf}) ex{k} = {frac_lit(c['Rhi'])} := by
  decide +kernel

theorem ent{k}_hi : Real.log 2 * shannonEntropy ({dist}) ≤ {stmt_lit(hi[k])} :=
  ent_hi_of_cert _ _ ({hv}) _ _ _ _ _ _ _ cert{k}_Rhi cert{k}_C (by decide +kernel)
""")

with open(os.path.join(OUT, "BaseNumerics.lean"), "w", encoding="utf-8") as f:
    f.write("""import HLL.BaseLaw

/-!
# Entropy certificates for the marginals of `P*` (generated)

Generated by `attempts/marton-inner-bound-tightness/code/hll42-lean/gen_lean_data.py`. For each
of the ten marginals `D` of HLL's Appendix-A law that occur in the Marton quantities of
`T^{⊗2}`, the exponent table `ex…` fixes `q = 2ᵃ 3ᵇ 5ᶜ 7ᵈ` per atom; the kernel recomputes the
certificate sums `certRlo`/`certRhi`/`certC` (`decide +kernel`), and `ent_lo_of_cert` /
`ent_hi_of_cert` (`HLL/BaseLaw.lean`) turn them, with `lb_prime_logs`, into enclosures of
`ln 2 · H(D)` (nats).
-/

namespace InfoTheory.HLL

open InfoTheory
""" + "".join(parts) + """
end InfoTheory.HLL
""")

summary = {k: (dec_lit(lo[k]) if "l" in NEED[k] else None, dec_lit(hi[k]) if "h" in NEED[k] else None)
           for k in CERT}
print(summary)
print("a_lo", float(a_lo), "b_lo", float(b_lo), "c_lo", float(c_lo), "d_lo", float(d_lo), "e_hi", float(e_hi))
