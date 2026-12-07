---
problem: wiretap-channel-compound-secrecy
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on
`2026-12-07-claude-opus-5-5-finite-letter-deficit.md` (commit `90ba18d1`), called "the
attempt" below, with its Lean module
`lean/InfoTheory/PaperProofs/CompoundWiretapFiniteLetter.lean` and script
`code/selector_finite_blocklength.py`.

- **Definitions:** $A_n$ in the attempt is exactly the $n$-letter expression of the
  Bjelaković–Boche–Sommerfeld (BBS) formula, and it is the frozen `compoundWiretapRateN`.
  $C_s=1/2$ is Lean-verified (`selector_capacity_exact`).
- **Claims 1–2 (Lean):** correct, faithfully stated, and kernel-replayed.
- **Claims 3–6 (pen and paper):** correct. I re-derived each one and checked them numerically
  by direct entropy evaluation, not through the attempt's rank formulas.
- **Claim 7:** mislabelled. The bounds $9/8\le A_4\le5/4$ are rigorous, not numerical. I split
  it into Claim 7 `[proved]` and Claim 8 `[numerical-evidence]`.
- **New evidence:** unconstrained non-linear search at $n=4$ saturates at $1.12497<9/8$. This
  suggests $A_4=9/8<5/4$, so the converse of Claim 1 is probably not tight for binary $n\ge4$.
- **Novelty:** I found no prior statement of the finite-letter converse, of non-attainment at
  every $n$, or of the $\Theta(n^{-1/2})$ rate. The ingredients (tag averaging, random
  $\mathbb F_2$ ranks, MDS/ramp share codes, the de Moivre mean absolute deviation) are
  classical.
- **Recommendation:** fold the result into the Note as one added theorem; do **not** upgrade
  to a Full Paper on this content alone. A Full Paper needs a family-level or general theorem;
  see the Recommendation section.

## Approach

1. Read `AGENTS.md`, the problem file, all five earlier attempts, the Note
   (`main.tex`, `REVIEW.md`), the frozen module, `Solutions/WiretapChannelCompoundSecrecy.lean`
   and the selector support modules.
2. Rebuilt the new module and replayed it with `leanchecker`.
3. Re-derived every claim by hand.
4. Wrote my own scripts (below). They evaluate $I(V;Y^n)-\max_sI(V;Z^n_s)$ directly from joint
   laws, check the error terms in exact rationals, and run a non-linear search at $n=4$.
5. Ran literature searches (listed under Novelty).

## Claims

1. **[proved]** (Definitions.) The attempt's $A_n$ equals the frozen
   `compoundWiretapRateN selectorChannel n`. It is the $n$-letter BBS expression for the
   no-CSI model. $A_n$ is superadditive, so the frozen `sSup` over $n$ equals the BBS limit.
2. **[proved]** (Claims 1–2 of the attempt.) The Lean statement `selector_rateN_le` is
   exactly $A_n\le\mathbb E\min(B_n,n-B_n)$ for the frozen objects. The module builds,
   `leanchecker` exits 0, and the module has no `sorry` or `native_decide`.
3. **[proved]** (Claims 3–6 of the attempt.) The closed form, the lower bound
   $A_n\ge U_n-6p^*$ with $p^*=\binom{n}{\lfloor n/2\rfloor}2^{-n}$, the expansion
   $A_n/n=\tfrac12-1/\sqrt{2\pi n}+O(n^{-3/2})$, $A_2=1/2$, $A_3=3/4$, and the $q$-ary
   MDS exactness for $n\le q+1$ are all correct as stated. The value $C_s^{(q)}$ used in
   Claim 6 needs the citation that I added.
4. **[proved]** (Label correction.) $9/8\le A_4\le5/4$ and $23/16\le A_5\le25/16$ are rigorous.
   They were labelled as numerical evidence.
5. **[numerical-evidence]** (Non-linear search.) Gradient ascent over unrestricted
   $P_{VX^4}$ finds no value above $9/8$:
   - $|V|=4$, 12 restarts: best $1.0306$.
   - $|V|=8$, 8 restarts: best $1.12477$.
   - $|V|=16$, 4 restarts: best $1.12497$.

   The same code finds $0.74998\approx A_3$ at $n=3$.
6. **[conjectural]** $A_4=9/8$. Hence the binary $A_n$ is strictly below the converse of
   Claim 1 for $n\ge4$.

## Details

**1. Definitions.** The frozen objective is
$\inf_sI(V;Y^n_s)-\sup_sI(V;Z^n_s)$ over a common $P_{VX^n}$ with the product channel
`(W s).power n`. This is the BBS no-CSI expression (arXiv:1106.2013v2, Sec. 3.3 and the
remark after Prop. 3.8), as recorded in the Note's REVIEW source audit. Liang et al.
Theorem 1 is the case $n=1$.

For the selector, `W s` sends $x$ to $(\mathrm{bob}(x,J),\mathrm{coord}(x,s))$ with a fair
$J$. Here $\mathrm{bob}(x,j)=\mathrm{pairCode}(j,x_j)$ reveals the tag. This matches the
attempt's description. Bob's marginal does not depend on $s$, so
$\min_s I(V;Y_s^n)=I(V;Y^n)$.

Superadditivity: take independent products of two prefix laws. Then the minimum of the sums
is at least the sum of the minima, and the maximum of the sums is at most the sum of the
maxima. Fekete's lemma gives $\sup_n A_n/n=\lim_n A_n/n$.

**2. Lean fidelity.** In `selector_rateN_le`:

- `Real.sSup_le` is used with the nonnegative bound, so an empty set causes no issue.
- Each feasible `joint s` is identified with `selectorTrial P s` pointwise, via
  `selectorTrial_pmf`. This is the frozen product-channel law, not a surrogate.
- `sInf` over states is bounded by state 0, and `sSup` over states is bounded above by the
  entropy bound.

`selectorMinBound` is $\sum_j2^{-n}\min(\#\{j_i\ne0\},\#\{j_i\ne1\})=\mathbb E\min(B,n-B)$.
`selector_finite_letter_strict` composes this with `selector_capacity_exact`.

`lake build InfoTheory.PaperProofs.CompoundWiretapFiniteLetter` succeeded (6839 jobs).
`lake env leanchecker` on the module exited 0 on 2026-12-07. The `run_cmd` guard covers the
nine headline declarations.

The pen-and-paper argument is also correct. Bob's output determines and is determined by
$(J^n,x_{J^n})$. $J^n$ is independent of $(V,X^n)$, so $I(V;Y^n)=\sum_j2^{-n}I(V;x_j)$ with
equality. The bound $I(V;x_j)\le I(V;z_s)+H(x_j\mid z_s)$ holds. The coordinate terms vanish
exactly where $j_i=s$.

**3. Lower bound and asymptotics.** I checked each step of the attempt's Claim 4 details.

- $(K,K+V)$ is uniform on $\mathbb F_2^{2k}$. This gives $H(x_j)=\operatorname{rk}G_{A^c}+\operatorname{rk}G_A$
  and $H(x_j\mid V)=\operatorname{rk}G$. Eve's leakage is zero in both states.
- $\mathbb E\dim\ker\le(2^k-1)2^{-m}$ by a union bound over nonzero vectors; transpose for $m<k$.
- $\min(b,k)+\min(n-b,k)-k=\min(b,n-b)$ for $k=\lfloor n/2\rfloor$: case $b\le k$ gives
  $n-b\ge k$; case $b\ge k+1$ gives $n-b\le\lceil n/2\rceil-1\le k$.
- $-\operatorname{rk}G\ge-k$ points the right way.
- $\sum_bP(B=b)2^{-|b-k|}\le3p^*$.
- $p^*\le\sqrt{2/(\pi n)}$, from $\binom{2m}{m}4^{-m}\le1/\sqrt{\pi m}$ and
  $\binom{2m+1}{m}2^{-2m-1}=\binom{2m+2}{m+1}4^{-m-1}$.

In exact rationals I verified $\mathbb E_GL(G)\ge U_n-6p^*$ and $\mathbb E_GL(G)\le U_n$ for
$2\le n\le40$, and the closed form $U_n=n/2-\lceil n/2\rceil\binom{n}{\lceil n/2\rceil}2^{-n}$
for $n<60$.

Numerically, $(n/2-U_n)-\sqrt{n/2\pi}\approx-0.0997/\sqrt n$ for even $n$, and
$1/(4\sqrt{2\pi})\approx0.0997$. So the $O(n^{-1/2})$ remainder in Claim 3 is right. Since
$6p^*=O(n^{-1/2})$, dividing by $n$ gives the $O(n^{-3/2})$ term.

The claim holds for $n=1$ as well, trivially. The restriction $n\ge2$ is harmless.

Only the leading term of the deficit is determined:
$A_n=n/2-\sqrt{n/2\pi}+O(n^{-1/2})$. The constant in the $n^{-1/2}$ term of $A_n$ is
undetermined. It lies between about $-4.8$ (the proved bound) and $+0.1$.

Direct evaluation of the explicit laws gives the following values.

| Scheme | Value | Bound |
|---|---|---|
| Repeated parity, $n=2$ | $0.5$ | $U_2=1/2$ |
| Repeated parity, $n=3$ | $0.75$ | $U_3=3/4$ |
| $n=4$, $G=(e_1,e_2,e_1{+}e_2,e_1)$ | $1.125$ | $U_4=5/4$ |
| $n=5$, $G=(e_1,e_1,e_2,e_2,e_1{+}e_2)$ | $1.4375$ | $U_5=25/16$ |

The attempt's script, run on a copy, reproduces its printed values. Its Shannon LP gives
$0.5$, $0.75$ and $1.25$ at $n=2,3,4$.

**4. $q$-ary MDS.**

- Upper bound: replace "one bit" by $\log_2q$; this holds for any coordinate alphabet of size
  $q$.
- Lower bound: a generator matrix of an $[n,k]_q$ MDS code (as an $n\times k$ matrix) has every
  $k$ rows independent. So $\operatorname{rk}G_S=\min(|S|,k)$ and $\operatorname{rk}G=k$, and
  the share scheme attains $\log_2q\cdot U_n$ exactly.
- Doubly extended Reed–Solomon codes give $[n,k]_q$ MDS codes for all $n\le q+1$.

Direct evaluation at $q=3$, $n=4$, rows $(1,0),(0,1),(1,1),(1,2)$ gives
$1.981203=\log_23\cdot5/4$. Equality needs a field, so $q$ must be a prime power. The
condition $n\le q+1$ is sufficient, not necessary.

The claim $C_s^{(q)}=\tfrac12\log_2q$ is not proved in the attempt. It follows from Claim 3 of
`2026-12-03-codex-attack-compound-wiretap.md`, which is pen-and-paper and unverified. It also
follows from Claim 4 of the attempt run over $\mathbb F_q$, where $q^{-|m-k|}$ replaces
$2^{-|m-k|}$. I added the citation in place.

**5–6. $A_4$.** Linear binary schemes stop at $9/8$, and so does the non-linear search
(Claim 5). The local optima found are not share schemes, since Eve's leakage is about 1.15
bits in both states, yet they reach the same value. Shannon-type inequalities give $5/4$. So
proving $A_4<5/4$ would need either a non-Shannon inequality or a structural argument that
uses the binary alphabet, consistent with the attempt's Dead Ends. The search is local and
heuristic and does not establish $A_4=9/8$.

**Scripts** (run with `python3 -I`; about 15 min total on a laptop).

<details><summary>referee_check.py (direct entropy evaluation; exact error-term check)</summary>

```python
from fractions import Fraction as F
from itertools import product
from math import comb, log2, sqrt, pi
from collections import defaultdict

def H(d): return -sum(p*log2(p) for p in d.values() if p > 0)
def mi(j):
    pv, py = defaultdict(float), defaultdict(float)
    for (v, y), p in j.items(): pv[v] += p; py[y] += p
    return H(pv) + H(py) - H(j)
def objective(P, n):  # P: (v, x) -> p, x = tuple of n pairs (a_i, b_i)
    bob = defaultdict(float)
    for (v, x), p in P.items():
        for j in product((0, 1), repeat=n):
            bob[(v, tuple((j[i], x[i][j[i]]) for i in range(n)))] += p/2**n
    eve = []
    for s in (0, 1):
        e = defaultdict(float)
        for (v, x), p in P.items(): e[(v, tuple(xi[s] for xi in x))] += p
        eve.append(mi(e))
    return mi(bob) - max(eve)
def share_scheme(G, k, n):  # V, K uniform on GF(2)^k; a = GK, b = G(K+V)
    par = lambda r, u: bin(r & u).count("1") & 1
    P = defaultdict(float)
    for v in range(2**k):
        for K in range(2**k):
            P[(v, tuple((par(G[i], K), par(G[i], K ^ v)) for i in range(n)))] += 1/4**k
    return P
U = lambda n: F(sum(comb(n, b)*min(b, n-b) for b in range(n+1)), 2**n)
for n in range(1, 60):
    c = (n+1)//2; assert U(n) == F(n, 2) - F(c*comb(n, c), 2**n)
for n in range(1, 400): assert comb(n, n//2)/2**n <= sqrt(2/(pi*n)) + 1e-15
print(objective(share_scheme([1, 1], 1, 2), 2), objective(share_scheme([1, 1, 1], 1, 3), 3),
      objective(share_scheme([1, 2, 3, 1], 2, 4), 4), objective(share_scheme([1, 1, 2, 2, 3], 2, 5), 5))
def ER(m, k):  # exact E rank of uniform m x k GF(2) matrix
    d = [F(1)] + [F(0)]*k
    for _ in range(m):
        nd = [F(0)]*(k+1)
        for r, p in enumerate(d):
            if p:
                up = 1 - F(2)**(r-k); nd[r] += p*(1-up)
                if r < k: nd[r+1] += p*up
        d = nd
    return sum(r*p for r, p in enumerate(d))
for n in range(2, 41):
    k = n//2; er = [ER(m, k) for m in range(n+1)]
    EL = sum(F(comb(n, b), 2**n)*(er[b]+er[n-b]) for b in range(n+1)) - er[n]
    assert U(n) - 6*F(comb(n, n//2), 2**n) <= EL <= U(n)
def qary(rows, q, k, n):
    P = defaultdict(float); vs = list(product(range(q), repeat=k))
    for v in vs:
        for K in vs:
            KV = tuple((K[t]+v[t]) % q for t in range(k))
            x = tuple((sum(r[t]*K[t] for t in range(k)) % q, sum(r[t]*KV[t] for t in range(k)) % q) for r in rows)
            P[(v, x)] += 1/q**(2*k)
    return P
print(objective(qary([(1, 0), (0, 1), (1, 1), (1, 2)], 3, 2, 4), 4), log2(3)*5/4)
```
</details>

<details><summary>a4_search.py (heuristic non-linear search; args n |V| restarts seed)</summary>

```python
import numpy as np, sys
from itertools import product
n, kv, R, seed = (int(a) for a in sys.argv[1:5]); rng = np.random.default_rng(seed)
X = list(product(range(4), repeat=n))  # x_i = (a_i, b_i) = (x>>1, x&1)
word = lambda x, sel: sum(((x[i] >> 1) if sel[i] == 0 else (x[i] & 1)) << i for i in range(n))
maps = np.array([[word(x, j) for x in X] for j in product((0, 1), repeat=n)])
def info(P, m):
    pv = P.sum(1); pvt = np.stack([P[:, m == t].sum(1) for t in range(2**n)], 1); pt = pvt.sum(0)
    L = np.where(pvt > 0, np.log2(np.maximum(pvt, 1e-300)/np.maximum(np.outer(pv, pt), 1e-300)), 0.)
    return float((pvt*L).sum()), L[:, m]  # value, gradient up to an additive constant
def f(P):
    bs = [info(P, m) for m in maps]; b = sum(v for v, _ in bs)/len(bs); gb = sum(g for _, g in bs)/len(bs)
    e = [info(P, maps[0]), info(P, maps[-1])]; s = int(e[1][0] > e[0][0])
    return b - e[s][0], gb - e[s][1]
best = -1
for r in range(R):
    th = rng.normal(size=(kv, len(X)))*rng.uniform(.5, 4); m1 = 0*th; m2 = 0*th
    for it in range(3000):
        P = np.exp(th - th.max()); P /= P.sum(); val, g = f(P)
        gt = P*(g - (P*g).sum()); gt /= max(abs(gt).max(), 1e-12)
        m1 = .9*m1 + .1*gt; m2 = .999*m2 + .001*gt**2; th += .05*m1/(np.sqrt(m2) + 1e-8)
    best = max(best, val); print(r, val, best, flush=True)
```
</details>

Runs: `a4_search.py 3 2 4 1` gives best $0.74998$. `4 4 12 2` gives $1.03055$.
`4 8 8 3` gives $1.12477$. `4 16 4 5` gives $1.12497$.

## Novelty

**Searches run** (2026-12-07):

1. "compound wiretap channel multi-letter secrecy capacity rate of convergence n-letter".
2. "Boche Schaefer Poor compound wiretap … Turing computable non-computable multi-letter".
3. "secret sharing random subset of shares two share vectors …".
4. "wiretap channel II erasure eavesdropper binomial random positions secrecy finite length".
5. "compound wiretap multi-letter expression strictly increasing … not attained …
   superadditive".
6. "regularized capacity formula rate of convergence n-letter gap order 1/sqrt(n)".

**Papers these searches returned:**

- BBS, arXiv:1103.0135 and arXiv:1106.2013. Section 4.2 there gives a CSI vs no-CSI example,
  not an $n$-letter rate.
- Boche–Schaefer–Poor, continuity, arXiv:1409.4752.
- Schaefer–Loyka, arXiv:1509.02182.
- The compound BCC paper arXiv:1411.0294.
- Boche–Grigorescu–Schaefer–Poor, arXiv:2501.11636, on computability tables.
- Subramanian–McLaughlin, "MDS codes on the erasure-erasure wiretap channel", arXiv:0902.3286.
- Erasure-wiretap strong-secrecy papers (arXiv:1004.5540) and finite-blocklength wiretap
  bounds (Yang–Schaefer–Poor, arXiv:1601.06055).

**Conclusions.**

- **The compound-wiretap statements.** I found no prior statement that a compound wiretap
  $n$-letter expression stays strictly below capacity at every $n$. I also found none with an
  explicit $\Theta(n^{-1/2})$ convergence rate. The literature calls the multi-letter
  expression "non-computable" and gives no rate.
- **The combinatorial quantity.** $\mathbb E\min(B,n-B)$ is what an encoder that knows the tag
  pattern could achieve with an MDS share code. In the per-pattern view, Bob holds $n-B$
  symbols of $a$ and $B$ of $b$, and Eve holds all of one stream. The exactness through
  $\operatorname{rk}G_S=\min(|S|,k)$ is the classical ramp-scheme property (Blakley–Meadows
  1984; Yamamoto 1986). It is the same mechanism as Ozarow–Wyner coset coding with MDS codes
  for the wiretap channel of type II, and the erasure–erasure wiretap MDS analysis.
- **Prior art for the bound itself.** I found no source that states $\mathbb E\min(B,n-B)$ as a
  secrecy value. The per-position "Bob learns one of two strings at random" structure also
  resembles random 1-out-of-2 oblivious transfer. I did not find an OT result that subsumes
  the bound, but I did not search that literature exhaustively.
- **Verdict.** The result is new to my search. The techniques are classical, and the
  contribution is one explicit example.

## Recommendation on a Full Paper upgrade

I score the finite-letter content added to the Note against the *IEEE T-IT* axes:

- **Correctness:** 5/5. The Lean converse and the hand-checked achievability both hold.
- **Novelty:** 3/5. It is the first explicit finite-letter rate for compound wiretap, but the
  example is a toy and the tools are classical.
- **Significance:** 2–3/5. It shows that the multi-letter formula cannot be truncated, in one
  example. It says nothing about general channels.
- **Exposition:** fine for a Note section.

**Strongest case for rejection.** "One four-input toy channel. The converse is a two-line
data-processing argument. The achievability is a standard random-linear-code computation.
The $\Theta(n^{-1/2})$ rate is the binomial mean absolute deviation, which is just the CLT
fluctuation of the tag count." A referee would say this deepens the Note's example but does
not change what is known about compound wiretap channels in general.

**Verdict.** Do not upgrade to a Full Paper on this content. Adding it to the Note as one
theorem with a corollary is worthwhile, after the Lean gate below. A Full Paper becomes
plausible with at least one of the following. Each is listed with its status.

1. **[sketch] Coordinate-selector family theorem.** For $k$ streams over $\mathbb F_q$, a
   selector law $p$ and an Eve family $\mathscr S$, the bound is
   $A_n\le\log_2q\,\mathbb E\min_{S\in\mathscr S}N_{S^c}(J^n)$. Here $N_T$ counts tags in $T$.
   The proof is the attempt's per-pattern argument. Matching MDS/ramp lower bounds should hold
   for large $q$.
   - This would give a rate dichotomy: deficit $\Theta(n^{-1/2})$ when two or more states tie
     in $\min_S p(S^c)$, and exponentially small when the minimizer is unique.
   - The dichotomy is a structural statement about when the regularized formula converges
     slowly.
2. **[heuristic] A general rate theorem.** A universal bound
   $C_s-A_n/n\le\varepsilon(n)$ for all compound wiretap channels of given alphabet sizes, or
   an impossibility result. A computable universal $\varepsilon(n)$, together with computable
   $A_n$ (support-lemma cardinality bound), would make $C_s$ computable. Any
   Boche–Schaefer–Poor-type non-computability result for compound wiretap capacity would rule
   it out. That link is worth checking first.
3. **[conjectural] Exact binary values.** $A_4=9/8$ and a binary asymptotic constant. These
   would need non-Shannon or binary-specific converses, and are hard.

**Lean formalizations needed first** (Lean gate, `paper/MANUSCRIPT_STANDARDS.md` §1.6):

- (a) The share-scheme identity $I(V;Y^n)=\mathbb E_A[\operatorname{rk}G_{A^c}+\operatorname{rk}G_A]-\operatorname{rk}G$
  with zero leakage, stated against `compoundWiretapRateN selectorChannel n`.
- (b) The exact small values $A_2=1/2$ and $A_3=3/4$. These follow from (a) with the
  all-ones $G$, plus `selector_rateN_le`. They are cheap and remove the "pen and paper" label
  from Claim 5.
- (c) The random-$G$ lower bound $A_n\ge U_n-6p^*$. This needs an expected-kernel-size bound
  over $\mathbb F_2$ and averaging to existence. It can be stated with any explicit
  $p^*\le c/\sqrt n$; Mathlib's central-binomial bounds are enough for a non-sharp constant.
- (d) The closed form of $U_n$ (Claim 3), as a finite combinatorial identity.
- (e) For the $q$-ary claim: a $q$-ary selector channel and the MDS exactness. Restrict to
  $n\le q$ to reuse the Reed–Solomon MDS lemma in `InfoTheory.Known`, unless doubly extended RS
  is added. Also a Lean proof of $C_s^{(q)}=\tfrac12\log_2q$, which is currently pen and paper
  only.

## Dead ends

- **Looking for a better non-linear scheme at $n=4$.** It found nothing above $9/8$.
- **Checking whether the Shannon LP could separate $A_4$ from $5/4$.** It cannot, as the
  attempt already recorded. I did not attempt non-Shannon inequalities.

## References

- Attempt under review: `2026-12-07-claude-opus-5-5-finite-letter-deficit.md`. Also
  `2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-compound-wiretap.md` (Claim 3:
  coordinate-selector capacity), `2026-12-03-codex-publication-d-audit.md`, and
  `2026-12-05-sol-lit-audit.md`.
- `paper/compound-wiretap-single-letter-disproof/main.tex` and `REVIEW.md`.
- I. Bjelaković, H. Boche, J. Sommerfeld, *Probl. Inf. Transm.* 49(1), 2013;
  arXiv:1106.2013v2; arXiv:1103.0135.
- Y. Liang, G. Kramer, H. V. Poor, S. Shamai, *EURASIP JWCN* 2009, Art. 142374.
- H. Boche, R. F. Schaefer, H. V. Poor, arXiv:1409.4752.
- L. H. Ozarow, A. D. Wyner, "Wire-tap channel II," *AT&T Bell Labs Tech. J.* 63(10), 1984.
- G. R. Blakley, C. Meadows, "Security of ramp schemes," CRYPTO 1984. H. Yamamoto, "Secret
  sharing system using (k,L,n) threshold scheme," *Electron. Commun. Jpn.* 69(9), 1986.
- A. Subramanian, S. W. McLaughlin, "MDS codes on the erasure-erasure wiretap channel,"
  arXiv:0902.3286.
