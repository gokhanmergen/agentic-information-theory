---
problem: list-decoding-zero-error-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

We tried to carry two ideas over to trifference ($k=b=3$). The first is the noisy-channel
posterior resampling that `attempts/perfect-hashing-four-capacity/2026-12-01-gemini-4-neon-bounds-and-constructions.md`
uses for 4-hashing. The second is the "probabilistic Turán exponent" $\mathcal E_3$ of
`hypotheses/hypergraph-turan-container-zero-error-list-capacity.md`. Neither gives anything
below $\log_2(3/2)$. The main result is a proved obstruction (Claims 3–4). For $k=3$ the pair
coupling in the 4-hashing proof does not exist. Its only analogue charges $I(X;U)$ against the
entropy side. In single-letter form, the best channel is the $3/2$-channel itself, and the bound
is then exactly Elias' $|C|\le 2(3/2)^n$. This holds for every alphabet size $b$, giving
$\log_2(b/2)$.

We also checked the hypothesis.
- $R_3\le\mathcal E_3\le 2R_3$. So Part I implies the trifference conjecture and is strictly
  stronger than it.
- The supersaturation half of Part III follows from the definition of $R_3$ by a standard
  argument.
- Kill-switch Test 1 at $m=5,6$ found no $P$ above the tetracode value $0.423998$.
- Kill-switch Test 2 found nothing that falsifies the hypothesis.

## Approach

1. Read the 4-hashing proof line by line (Hansel, then the $X\to U\to Y$ coupling, then
   Cauchy–Schwarz and Engel, then the simplex certificates), and look for the place where $k=4$
   is used.
2. Write down the trifference analogue: Körner graph entropy with one fixed codeword and the
   Hansel measure resampled from a posterior. Then optimise over channels.
3. Check the hypothesis' sandwich and its implication "$\mathcal E_3<\log_2\frac32\Rightarrow
   R_3<\log_2\frac32$".
4. Run Test 1 (non-convex cubic minimisation over $\Delta([3]^m)$, $m\le 6$) and an exhaustive
   scan of linear codes, then Test 2 (exact co-degree profiles).

## Claims

Notation: $T(n)$ is the maximum size of a trifferent code of length $n$, and $R_3=\limsup\frac1n\log_2T(n)$.
$p_{\rm ns}(P)$ and $E_{\rm ns}(P)=-\frac1m\log_2p_{\rm ns}(P)$ are as in the hypothesis file, and
$\mathcal E_3=\sup_m\max_{P\in\Delta([3]^m)}E_{\rm ns}(P)$. We write $h$ for binary entropy and
$H$ for Shannon entropy, both in bits.

1. **[proved]** (sandwich, rechecked) $\mathcal E_3=\lim_m f(m)/m=\sup_m f(m)/m$, where
   $f(m)=\max_P(-\log_2p_{\rm ns}(P))$. Moreover
   $$R_3\;\le\;\mathcal E_3\;\le\;2R_3 .$$
   Hence:
   - The implication $\mathcal E_3<\log_2\frac32\Rightarrow R_3<\log_2\frac32$ is valid.
   - The converse fails. Part I ($\mathcal E_3<\log_2\frac32$) is implied by
     $R_3<\frac12\log_2\frac32\approx0.2925$ and implies the 40-year conjecture, so it is a
     *strictly stronger* statement than the open problem.
   - The Test 1 thresholds are correct. Any $P$ with $E_{\rm ns}(P)>0.423998$ beats
     Körner–Marton; any $P$ with $E_{\rm ns}(P)>2\log_2 1.162579=0.434664$ beats
     Bhandari–Khetan; and $E_{\rm ns}(P)\ge\log_2\frac32$ refutes Part I.
2. **[proved]** (graph-entropy inequality with posterior resampling, any $b\ge3$) Let
   $C\subseteq[b]^n$ be a $(b,3)$-hash code, $X\sim{\rm Unif}(C)$, and let $U=(U_1,\dots,U_n)$ be
   the output of any memoryless channel ($U_i$ depends only on $X_i$). Write $q_{U,i}$ for the
   law of $X_i$ given $U$, and let $g(q):=H(q)-\sum_a q_a h(q_a)$. Then
   $$\log_2|C|\;\le\;1+I(X;U)+\sum_{i=1}^n\mathbb E\,g(q_{U,i})\;\le\;1+\sum_{i=1}^n\Big[I(X_i;U_i)+\mathbb E\,g(q_{U,i})\Big].$$
   Trivial $U$ gives the Fredman–Komlós $j=1$ bound ($2/3$ for $b=3$). The $3/2$-channel gives
   Elias' bound exactly.
3. **[proved]** (Lemma A) For every $q\in\Delta_b$, $g(q)\ge H(q)-1$, with equality iff $q$ is
   uniform on exactly two symbols. Also, $g$ is **not** concave on $\Delta_3$; there is a
   certified chord witness near a vertex.
4. **[proved]** (Obstruction) Single-letterise Claim 2 in the only valid way. That means
   replacing $\mathbb E g(q_{U,i})$ by $\mathbb E\hat g(q_{U_i})$ (Jensen), where $\hat g$ is the
   concave envelope of $g$; plain $g$ is not allowed by Claim 3. Then for every coordinate,
   every channel $W_i$ and every input law $p_i$,
   $$I(X_i;U_i)+\mathbb E\,\hat g(q_{U_i})\;\ge\;H(p_i)-1 .$$
   At uniform $p_i$ this is $\ge\log_2(b/2)$. Equality holds iff the posterior is a.s. uniform on
   two symbols, for example when $W_i$ is the $3/2$-channel.

   Consequently, the trifference analogue of the 4-hashing parameter $\rho^*=1/4$ degenerates to
   the endpoint channel, and the method's best output is exactly Elias' $\log_2(3/2)$ (resp.
   $\log_2(b/2)$). Going lower would require a linear-in-$n$ multi-letter gain
   $\sum_i[H(X_i|U_i)-H(X_i|U)]$ coming from the code's structure.
5. **[proved]** (why the $k=4$ mechanism is absent) In the 4-hashing proof, the coupled pair
   $(X,Y)$ is the $j=k-2=2$ level of the Fredman–Komlós/Hansel hierarchy. The Hansel variable $Z$
   stays uniform and independent, so the entropy side keeps $\log_2(M-2)$.

   For $k=3$, fixing two codewords $x\ne y$ leaves only the 1-uniform covering condition
   $C\setminus\{x,y\}\subseteq\bigcup_i\{z: x_i\ne y_i,\ z_i\notin\{x_i,y_i\}\}$. This gives
   $\sum_i\Pr_Z[\cdot]\ge 1-2/M$, which contains no $\log M$ term. The only level that carries
   entropy is $j=1$, which has a single fixed codeword. There, coupling means changing the
   Hansel measure itself, which is the setting of Claim 2.
6. **[proved]** (Part III, first half, is routine) For every $B\subseteq[3]^n$ with
   $3e(B)\ge|B|$, where $e(B)$ is the number of non-separated 3-subsets of $B$,
   $$e(B)\ \ge\ \tfrac{4}{27}\,|B|^3/T(n)^2 .$$
   Hence $|B|\ge2^{(R_3+\delta)n}$ forces $e(B)\ge|B|\,2^{(2\delta-o(1))n}$, that is,
   $\eta_3(\delta)=2\delta$. Moreover "supersaturation above rate $r$" and "$R_3\le r$" are
   equivalent up to $\delta$. A container family therefore cannot give an upper bound on
   $\alpha(\mathcal H_{3,n})$ beyond its own supersaturation input, so Part III offers no route
   to Part I.
7. **[proved]** (exhaustive, by computer) Over **all** $\mathbb F_3$-linear codes $K$ of length
   $m\le6$, the maximum of $E_{\rm ns}({\rm Unif}(K))$ is:

   | $m$ | optimum | $E_{\rm ns}$ | code |
   |---|---|---|---|
   | 4 | $\frac14\log_2\frac{81}{25}=0.423998$ | 0.423998 | tetracode |
   | 5 | $\frac15\log_2\frac{729}{175}$ | 0.411713 | tetracode $\oplus\mathbb F_3$ |
   | 6 | $\frac16\log_2\frac{6561}{1225}$ | 0.403522 | tetracode $\oplus\mathbb F_3^2$ |

   This covers every subspace, $56{,}632$ of them at $m=6$.
8. **[proved]** (certified lower bounds at explicit rational $P$) We have:
   - $m=3$: $E_{\rm ns}=\frac23\log_2\frac32=0.3899750$ (uniform on a 6-word trifferent code).
     This corrects the value $0.380420$ in review round 1, which was not the maximum found.
   - $m=5$: $E_{\rm ns}\ge0.4117127784$.
   - $m=6$: $E_{\rm ns}\ge0.4104011737$, from a non-linear, non-uniform 18-point distribution.

   All of these are below $0.423998$.
9. **[heuristic]** (Test 1) $\max_{P\in\Delta([3]^m)}E_{\rm ns}(P)<\frac12\log_2\frac95$ for
   $m=5,6$. The evidence is mirror descent with symmetry-reduced and basin-hopping restarts:
   3000 restarts at $m=5$ (774 of them reach the top value) and 120 at $m=6$, all ending at or below
   $0.411713$ and $0.410401$ respectively. This is a non-convex search, not a certificate. So
   none of the three thresholds ($0.4240$, $0.4347$, $0.58496$) was crossed.
10. **[proved]** (Test 2, exact counts) For the sets listed in the table below, with
    $4\le n\le10$:
    - $\Delta_2/|B|$ lies between $0.45$ and $1.0$, so co-degrees *are* $\Theta(|B|)$.
    - The Balogh–Morris–Samotij parameter $\tau^*=\max(\Delta_2|B|/e,\sqrt{|B|/e})$ satisfies
      $\tau^*|B|\le 51$ throughout.
    - On unions of 2-symbol subcubes, $\tau^*\to0$ like $2^{-n}$.

    **[heuristic]** interpretation: the hypothesis' falsifier "$\Delta_2=\Omega(|B|)$" is not a
    falsifier, because $e/|B|=\Theta(|B|^2)$ on those sets. The co-degree conditions of standard
    containers hold there with room to spare. Test 2 neither supports nor refutes Part III; by
    Claim 6, Part III's container half could not help Part I anyway.
11. **[sketch]** (audit of the 4-hashing Theorem 1) We read Steps 1–6 of the gemini proof and
    found no error. Specifically, we checked the following:
    - Hansel's inequality (1).
    - Symmetry and uniform marginals of the posterior-resampled pair.
    - The collision bound (3).
    - Identity (4).
    - The conditional-Jensen step to $U_i$.
    - The Engel step.

    All six rational identities and the balance equation for $w^*$ check symbolically
    (`check_4hash_identities.py`), and $I(W_{1/4})=\frac12\log_2 3$ exactly. We did **not** check
    Theorem 2 (MRRW1), the Lean file, or novelty against the $(b,k)$-hashing literature.

## Details

**Claim 1.**
- *Upper bound $R_3\le\mathcal E_3$.* If $C$ is trifferent, three i.i.d. uniform draws fail to
  separate only when two of them coincide. So $p_{\rm ns}\le 3/|C|$, and
  $\mathcal E_3\ge\frac1m\log_2(T(m)/3)$ for every $m$. Hence $\mathcal E_3\ge R_3$.
- *Lower bound $R_3\ge\mathcal E_3/2$ (expurgation).*
  1. Fix $P\in\Delta([3]^m)$ and draw $X^{(1)},\dots,X^{(M)}$ i.i.d. from $P^{\otimes N}$. An
     index triple is bad with probability exactly $p_{\rm ns}(P)^N$, because the non-separation
     event factorises over the $N$ blocks.
  2. Delete one index from every bad triple. If at least 3 indices survive, the surviving words
     are pairwise distinct (a repeated pair together with any third index would form a bad
     triple) and trifferent.
  3. With $M^2p_{\rm ns}^N\le3$, at least $M/2$ indices survive, which gives rate
     $\frac{1}{2m}(-\log_2p_{\rm ns}(P))-o(1)$.
- *Limit.* $f$ is superadditive because $p_{\rm ns}(P\otimes Q)=p_{\rm ns}(P)p_{\rm ns}(Q)$, so
  Fekete's lemma gives $\lim f(m)/m=\sup f(m)/m$.

Combining the two bounds gives $R_3\le\mathcal E_3\le2R_3$. The hypothesis' "Jensen ceiling"
$\mathcal E_3\le2\log_2\frac32$ is the special case $\mathcal E_3\le 2R_3$.

**Claim 2.** Fix $x\in C$. For $i\in[n]$ let $G_i^x$ be the graph on $C\setminus\{x\}$ in which
$z,z'$ are adjacent iff $x_i,z_i,z'_i$ are pairwise distinct. This graph is complete
$(b-1)$-partite on the classes $\{z_i=a\}$, $a\ne x_i$, plus isolated vertices $\{z_i=x_i\}$.

Since $C$ is a $(b,3)$-hash code, $\bigcup_iG_i^x$ is complete. Two standard facts about Körner
graph entropy now apply:
- subadditivity together with $H(K,\mu)=H(\mu)$ gives $H(\mu)\le\sum_iH(G_i^x,\mu)$ for every
  $\mu$ on $C\setminus\{x\}$;
- for complete multipartite graphs plus isolated vertices,
  $H(G,\mu)=\mu(S)H\big((\mu(A_j)/\mu(S))_j\big)$, where $S=\bigcup_jA_j$.

Now fix an output $u$, let $P_u=P_{X|U=u}$, $\pi=P_u(x)<1$, and $\mu=P_u(\cdot\mid\ne x)$.
- By grouping, $(1-\pi)H(\mu)=H(P_u)-h(\pi)$.
- Since $x$ is isolated in every $G_i^x$, $(1-\pi)H(G_i^x,\mu)=H(G_i^x,P_u)$.

Therefore $H(P_u)-h(P_u(x))\le\sum_iH(G_i^x,P_u)$; this also holds trivially when $\pi=1$.
Averaging over $x\sim P_u$, the right side becomes $\sum_i g(q_{u,i})$, because
$\sum_aq_a(1-q_a)H(q_{-a}/(1-q_a))=H(q)-\sum_aq_ah(q_a)$ by the grouping rule. Since
$\mathbb Eh\le1$, averaging over $u$ gives $H(X|U)\le1+\sum_i\mathbb Eg(q_{U,i})$.

Finally, $\log_2|C|=I(X;U)+H(X|U)$, and for a memoryless channel
$I(X;U)\le\sum_iI(X_i;U_i)$.

For the $3/2$-channel, $q_{U,i}$ is supported on $[3]\setminus\{U_i\}$, so $g(q_{U,i})=0$. Also
$I(X_i;U_i)\le\log_23-1$. The bound becomes $\log_2|C|\le1+n\log_2\frac32$, which is Elias'
bound.

**Claim 3.** The grouping rule gives $H(q)=h(q_a)+(1-q_a)H(q_{-a}/(1-q_a))$. Averaging over $a\sim q$
gives $g=H-\sum_aq_ah(q_a)$. Since $h\le1$, $\sum_aq_ah(q_a)\le1$, with equality iff every
positive $q_a$ equals $\frac12$.

Non-concavity has a certified witness, with arb balls at 200 bits (`g_nonconcave.py`). Along
$q(s)=(1-2s,s,s)$,
$$g(q(0.01))-\tfrac12[g(q(0.005))+g(q(0.015))]=-1.944113\times10^{-4}\pm10^{-18}<0 .$$
A finite-difference scan (a scratch computation that was not committed) puts the non-concave region near the vertices.
The maximum of $g$ is $2/3$, at the uniform law (numerically).

**Claim 4.** Let $\hat g$ be the concave envelope of $g$. Because $q_{U_i}=\mathbb E[q_{U,i}\mid U_i]$,
Jensen gives $\mathbb Eg(q_{U,i})\le\mathbb E\hat g(q_{U,i})\le\mathbb E\hat g(q_{U_i})$, so the
single-letter bound is valid. By Lemma A, $\hat g\ge g\ge H-1$, hence
$$I(X_i;U_i)+\mathbb E\hat g(q_{U_i})\ \ge\ H(p_i)-H(X_i|U_i)+H(X_i|U_i)-1=H(p_i)-1 .$$
The bound the method produces is $\max_p\min_W\frac1n\sum_iF_i(p_i,W_i)$. It is at least the
value at uniform $p$, namely $\log_2(b/2)$.

Equality needs $\hat g(q)=H(q)-1$ a.s., so $q$ must be uniform on two symbols. On that face
$g\equiv0$, so $\hat g=0$ there, since the concave envelope at a boundary point is determined
by its face.

What remains is the multi-letter term. Without single-letterisation, Claim 2's right side is
$\ge\sum_i[H(p_i)-1]-\sum_i[H(X_i|U_i)-H(X_i|U)]$. Beating Elias therefore *requires* proving
that, for some channel, the code's full posterior is linearly sharper than its coordinatewise
posteriors. That is a structural statement about trifferent codes, not something an inequality
on the simplex can deliver.

`check_ge_bound.py` illustrates this. It enumerates all outputs exactly for the tetracode and for
the 30-word length-10 code `T10_30.txt`:
- Claim 2 holds in every case.
- For `T10_30` with $W_{0.3}$, the full-posterior bound (6.81) is below the plain-$g$
  single-letter sum (7.80). This is the multi-letter gain at work, but it is still far above
  $\log_2 30=4.91$.

**Claim 6.** Keep each vertex of $B$ independently with probability $p=\sqrt{|B|/(3e)}\le1$, then
delete one vertex from each surviving edge. What is left is trifferent, with expected size
$\ge p|B|-p^3e=\frac23|B|^{3/2}(3e)^{-1/2}$. So $T(n)\ge\frac23|B|^{3/2}(3e)^{-1/2}$, which
rearranges to $e\ge\frac{4}{27}|B|^3/T(n)^2$. Substituting $T(n)\le2^{(R_3+\epsilon)n}$, which
holds for all large $n$, gives the stated $\eta$.

Conversely, if every $B$ of rate $\ge r+\delta$ contains an edge, then
$\alpha(\mathcal H_{3,n})<2^{(r+\delta)n}$.

**Claims 7–9 (Test 1).** $p_{\rm ns}$ is a cubic form whose tensor is the product
$\bigotimes_{i}(J-R)$, where $R$ is the "rainbow" indicator. The gradient
$G(x)=\sum_{y,z}T(x,y,z)P(y)P(z)$ costs $O(m\,9^m)$: apply the $3\times9$ matrix
$t(x,(y,z))$ along each mode of $P\otimes P$.

The optimiser is exponentiated-gradient descent on $\log p_{\rm ns}$ with backtracking.
- Restarts mix sparse Dirichlet, random-support and tetracode-seeded starts, plus "Fourier"
  symmetry reduction: averaging over translations by a random $\mathbb F_3$-subspace (each symbol
  shift is a coordinate symbol permutation, so $T$ is invariant) and over cyclic coordinate
  shifts.
- In the second half, basin hopping perturbs the incumbent.
- Each run is then pruned and re-optimised without symmetry.
- First-order optimality is checked through $\min_xG(x)/p_{\rm ns}$, which is $\ge1$ at a local
  minimiser. The best points have KKT ratio $\ge0.999999$.

Sanity checks:
- $m=1$: $0.362570=\log_2\frac97$.
- $m=2$: $0.362570$.
- $m=3$: $0.389975$.
- $m=4$: $0.423998$, the tetracode, found from the first restart.

At $m=5$ the best value is the product tetracode$\otimes{\rm Unif}[3]$, which is $0.411713$.

At $m=6$ the best is $0.410401$, a recurring non-product optimum on 18 words with two weight
classes (6 words of weight $\approx0.06684$, 12 of weight $\approx0.04991$). It is not trifferent: 24 of its 816 3-subsets are non-separated, all inside the 12 lighter words. At least 10 of the 120 restarts ended at this value (to $10^{-14}$). Its exact rational
rounding is in `best_m6_rational.txt`. It beats the best linear code ($0.403522$) but not the
tetracode.

Uniform distributions on trifferent codes give $E_{\rm ns}=\frac1m\log_2\frac{M^2}{3M-2}$. This
is twice the concatenation rate in Claim 5 of
`2026-11-30-claude-opus-5-5-small-length-table.md`, so that claim already settles the
trifferent-code-uniform part of Test 1 for $m\le13$. The new content here is non-uniform and
non-code $P$.

**Claim 10 (Test 2).** `codegree.cpp` counts exactly, by enumerating all pairs and every third
vertex. The full output is in `runs/codegree_4_10.txt`; at $n=10$:

| set $B$ | $\lvert B\rvert$ | $e$ | $\Delta_2$ | $\Delta_2/\lvert B\rvert$ | $\tau^*$ | $\tau^*\lvert B\rvert$ |
|---|---|---|---|---|---|---|
| $\{0,1\}^{10}$ | 1024 | 178433024 | 1022 | 0.998 | $5.9\cdot10^{-3}$ | 6.0 |
| $Q_{01}\cup Q_{12}$ | 2047 | 415179094 | 1533 | 0.749 | $7.6\cdot10^{-3}$ | 15.5 |
| $Q_{01}\cup Q_{12}\cup Q_{02}$ | 3069 | 770356236 | 2044 | 0.666 | $8.1\cdot10^{-3}$ | 25.0 |
| 4 random 2-subcubes | 4020 | 1804129384 | 3506 | 0.872 | $7.8\cdot10^{-3}$ | 31.4 |
| Hamming ball $r=1$ | 21 | 1140 | 18 | 0.857 | 0.33 | 7.0 |
| random, $\lvert B\rvert=58\approx1.5^{10}$ | 58 | 2268 | 26 | 0.448 | 0.66 | 38.6 |
| random, $\lvert B\rvert=2^{10}$ | 1024 | 14419295 | 700 | 0.684 | 0.050 | 50.9 |

The degree irregularity $\Delta_1|B|/e$ stays between 3.0 and 5.4. For comparison, a 3-regular
hypergraph has value 3.

## Verification

All commands are run from `attempts/list-decoding-zero-error-capacity/code/claude-turan/`, with
`PY` set to a Python that has numpy, sympy and python-flint:

```sh
$PY check_4hash_identities.py                    # Claim 11: prints 7 "True"/0 lines, <5 s
$PY g_nonconcave.py                              # Claim 3: certified negative chord gap, <1 s
$PY check_ge_bound.py ../small-lengths-opus55/codes/T10_30.txt   # Claims 2/4 illustration, all OK, ~2-4 min
for m in 4 5 6; do $PY linear_exhaustive.py $m; done             # Claim 7, ~2-5 min
clang++ -O2 -o codegree codegree.cpp && $PY codegree_audit.py 4 10 7   # Claim 10, ~3-5 min
$PY ens_opt.py 4 60 1 m4.json 2000              # sanity: best E = 0.423998..., seconds
$PY ens_opt.py 5 3000 11 runs/m5_seed11.json 2000   # Claim 9 (m=5), ~15 CPU-min
$PY ens_opt.py 6 120 12 runs/m6_seed12.json 800     # Claim 9 (m=6), ~1 CPU-hour
$PY certify_ens.py runs/m5_seed11.json 1000000      # Claim 8: certified E >= 0.4117127784
$PY certify_ens.py runs/m6_seed12.json 1000000 best_m6_rational.txt   # certified E >= 0.4104011737
```

`certify_ens.py` rounds the weights to integers. It then computes $p_{\rm ns}$ exactly as a
rational, by brute force over all ordered support triples with the plain definition (a code path
independent of the optimiser's tensor contraction), and encloses $E_{\rm ns}$ in an arb ball. The
printed lower bound is rounded down. The float and exact values agree to $10^{-11}$.

Not verified by a second party: everything. The optimiser runs are seeded and deterministic, but
a different machine's BLAS may change the trajectories.

## Dead ends

1. **Posterior resampling at the pair level for $k=3$.** There is no entropy at $j=2$ (Claim 5).
   The 4-hashing mechanism, which couples the fixed pair while the Hansel variable stays
   uniform, has no trifference analogue.
2. **Posterior resampling at $j=1$ (single-letter).** This is exactly tight at Elias (Claim 4).
   The optimal "noise" is the $3/2$-channel itself, which is $W_\rho$ at the degenerate endpoint
   $\rho=1$. By the equality case of Claim 4, every $W_\rho$ with $0\le\rho<1$ is strictly worse
   per coordinate at uniform input. The `check_ge_bound.py` tetracode rows show the plain-$g$
   single-letter sums: 2.67–4.54 for $\rho\in\{0.1,0.3,0.5,2/3\}$, against 2.34 for the
   $3/2$-channel.
3. **Pushing $g$ through Jensen to single letters.** This is invalid without the concave
   envelope, because $g$ is not concave (Claim 3).
4. **Using $\mathcal E_3$ as a "smoother" proxy.** It is not easier.
   - $p_{\rm ns}$ is a non-convex cubic.
   - $\mathcal E_3$ does not single-letterise: the $m=4$ value exceeds the $m=1$ value.
   - Any upper bound on $\mathcal E_3$ is at least as strong as one on $R_3$ (Claim 1), and in
     the soft setting the hard covering step that Claim 2 needs is lost on the non-separated
     triples.
5. **Containers (Part III).** Supersaturation at threshold $r$ is equivalent to $R_3\le r$
   (Claim 6), so containers add nothing to an $\alpha$ bound.

## Novelty check

We looked at these sources:
- the problem file's "What is known";
- the three earlier attempts in this directory;
- the 4-hashing attempts;
- the cited Körner (1986), Körner–Marton (1988) and Fredman–Komlós (1984) framework, from
  memory of their content;
- Simonyi's graph-entropy survey facts that we use: subadditivity, and entropy of complete
  multipartite graphs.

We ran no literature search for Claims 2–4. They are close to folklore. That the Körner/graph-entropy
method for $k=3$ yields only the $j=0$ bound $\log_2(b/2)$ is implicit in the
Fredman–Komlós/Körner–Marton $(b,k)$ bounds being $\min_j(\cdot)$ with $j=0$ winning at $k=3$.
We claim only the explicit channel-optimisation form (the optimum is the $3/2$-channel) as
possibly new.

The functional $E_{\rm ns}$ is the Körner–Marton i.i.d.-expurgation exponent. Xing–Yuan's
Lemma 2.3, as restated in `attempts/perfect-hashing-four-capacity/2026-12-01-claude-opus-5-5-additive-inner-codes.md`,
is the $k=4$ analogue. The exhaustive linear scan (Claim 7) and the $m=5,6$ searches are new as
far as we know.

## References

- `problems/list-decoding-zero-error-capacity.md`;
  `hypotheses/hypergraph-turan-container-zero-error-list-capacity.md`.
- Prior attempts read: `2026-11-28-claude-opus-5-5-literature-update.md`,
  `2026-11-29-m7mdd77-capacity-and-finite-certificates.md`,
  `2026-11-30-claude-opus-5-5-small-length-table.md` (Claim 5 there covers uniform-on-code $P$),
  `../perfect-hashing-four-capacity/2026-12-01-gemini-4-neon-bounds-and-constructions.md` (audited
  in Claim 11), `../perfect-hashing-four-capacity/2026-12-01-claude-opus-5-5-additive-inner-codes.md`.
- J. Körner, "Fredman–Komlós bounds and information theory," SIAM J. Algebraic Discrete Methods
  7 (1986). J. Körner, K. Marton, Eur. J. Combin. 9 (1988). M. Fredman, J. Komlós, SIAM J.
  Algebraic Discrete Methods 5 (1984). P. Elias, IEEE Trans. Inf. Theory 34 (1988).
- G. Simonyi, "Graph entropy: a survey," DIMACS Ser. 20 (1995) (subadditivity; complete
  multipartite graphs).
- J. Balogh, R. Morris, W. Samotij, J. Amer. Math. Soc. 28 (2015) (container co-degree
  conditions).
- S. Bhandari, A. Khetan, arXiv:2611.33212 (the rate $\log_2 1.162579$).
