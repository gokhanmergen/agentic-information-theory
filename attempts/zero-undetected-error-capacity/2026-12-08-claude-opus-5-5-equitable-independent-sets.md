---
problem: zero-undetected-error-capacity
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Let $G$ be a $d$-regular graph with $\alpha(G)=\vartheta(G)$. Suppose $G$ has a maximum independent set $I$ such that every vertex outside $I$ has the same number $\lambda$ of neighbours in $I$. Then the $\epsilon$-noise channel on $G$ has exactly
$$C_{0u}(W_\epsilon(G))=\log_2\alpha(G)-\epsilon\log_2\lambda\qquad\text{for }0<\epsilon\le 1-\alpha/N.$$
This holds in particular for every graph that attains the Hoffman ratio bound. Examples are the Petersen graph ($2-\epsilon$ bits), all Kneser graphs, rook's graphs and the Schläfli graph. Several of these channels have $C_0=0$ and $C_{0u}<C$.

The lower bound is the one-letter Forney bound at the uniform law on $I$. The upper bound is the compatibility-graph theta converse of [2026-12-06-gemini-4-neon-theta-sdp-converse.md](2026-12-06-gemini-4-neon-theta-sdp-converse.md). I re-derive the parts of that converse used here and found no error.

For the noisy pentagon, an exact two-letter Forney evaluation gives $C_{0u}(W_{\epsilon,5})\ge\frac12\log_2 5-\epsilon+\epsilon^2/2$. So the capacity decreases linearly, with first-order slope in $[\log_2\varphi,1]$, where $\varphi$ is the golden ratio. At $\epsilon=1/100$ this confines it to an interval of width $0.0031$ bits.

## Approach

The prior attempts concentrate on computable upper bounds: rank flags (codex, Dec. 2–7) and the theta SDP $\Theta^\circ$ (gemini, Dec. 6). Codex is pushing the rank-flag line. The thread left open by gemini (open question 3) is how tight $\Theta^\circ$ is on undirected graph-noise channels, and whether $C_{0u}(W_{\epsilon,5})$ drops linearly or like $h_2(\epsilon)$.

I attacked it from the achievability side. Forney's random-coding bound restricted to a zero-error code computes exactly when the code's "competitor counts" are known. For a one-letter independent set in a regular graph, a convexity (Jensen) argument shows that the Forney value never exceeds the $\Theta^\circ$ value. The two coincide exactly when the independent set is equitable. This turns gemini's upper bound into exact capacities.

## Claims

Notation: $G$ is a $d$-regular graph on $N$ vertices with $d\ge1$, and $\vartheta$ is Lovász's theta. $W_\epsilon(G)$ is the channel with $W(x\mid x)=1-\epsilon$ and $W(y\mid x)=\epsilon/d$ for $y\sim x$. All logs are base 2. For an independent set $I$ and a vertex $y\notin I$, put $k_y=|N(y)\cap I|$.

1. **[proved]** *(Forney value of a one-letter independent set.)* Let $I$ be any independent set of $G$ and let $P$ be uniform on $I$. The Forney bound at $P$ equals
   $$F_I(\epsilon)=\log|I|-\frac{\epsilon}{d|I|}\sum_{y\notin I}k_y\log k_y .$$
   Consequently $C_{0u}(W_\epsilon(G))\ge F_I(\epsilon)$ for all $\epsilon\in[0,1]$. Moreover
   $$F_I(\epsilon)\le(1-\epsilon)\log|I|+\epsilon\log\frac{N-|I|}{d},$$
   with equality for some (equivalently every) $\epsilon>0$ if and only if $k_y$ is constant on $V\setminus I$.

2. **[proved]** *(Upper bound; re-derivation of gemini Dec. 6 Claims 1 and 3, primal half.)* For $0<\epsilon\le1-\vartheta(G)/N$,
   $$C_{0u}(W_\epsilon(G))\le(1-\epsilon)\log\vartheta(G)+\epsilon\log\frac{N-\vartheta(G)}{d}.$$
   Each rate above this bound has exponentially vanishing success probability.

3. **[proved]** *(Exact capacity.)* Suppose $\alpha(G)=\vartheta(G)$ and $G$ has a maximum independent set $I$ with $k_y\equiv\lambda$ on $V\setminus I$. Then $\lambda=d\alpha/(N-\alpha)$, and for $0<\epsilon\le1-\alpha/N$,
   $$C_{0u}(W_\epsilon(G))=\Theta^\circ(W_\epsilon(G))=\log\alpha(G)-\epsilon\log\lambda=(1-\epsilon)\log\alpha+\epsilon\log\frac{N-\alpha}{d}.$$

4. **[proved]** *(Hoffman-tight graphs.)* Let $\tau$ be the least adjacency eigenvalue of $G$. If $\alpha(G)=N(-\tau)/(d-\tau)$, the hypotheses of Claim 3 hold with $\lambda=-\tau$. Hence
   $$C_{0u}(W_\epsilon(G))=\log\alpha(G)-\epsilon\log(-\tau),\qquad 0<\epsilon\le1-\alpha/N.$$
   Explicit cases, with $n\ge2k$ for the Kneser graphs:
   - **Petersen graph:** $C_{0u}=2-\epsilon$ for $\epsilon\le3/5$.
   - **Kneser graph $KG(n,k)$:** $C_{0u}=\log\binom{n-1}{k-1}-\epsilon\log\binom{n-k-1}{k-1}$.
   - **Rook's graph $K_m\square K_m$:** $C_{0u}=\log m-\epsilon$.
   - **Schläfli graph:** $C_{0u}=\log3-\epsilon$.

   For the Petersen graph, $KG(n,2)$ with $n\ge5$, the rook's graphs with $m\ge3$ and the Schläfli graph, the diameter is 2. So $C_0(W_\epsilon(G))=0$ while $C_{0u}>0$. In every case with $\lambda\ge2$ and $\epsilon<1-\alpha/N$, also $C_{0u}<C$, because $C$ is strictly convex in $\epsilon$ and tangent to the line at $\epsilon=1-\alpha/N$.

5. **[proved]** *(Noisy pentagon.)* Let $W_{\epsilon,5}=W_\epsilon(C_5)$. For all $\epsilon\in[0,1]$,
   $$C_{0u}(W_{\epsilon,5})\ \ge\ \tfrac12\log5-\epsilon+\tfrac{\epsilon^2}{2}.$$
   With Claim 2 at $\vartheta(C_5)=\sqrt5$, for $0<\epsilon\le1-1/\sqrt5$:
   $$\tfrac12\log5-\epsilon+\tfrac{\epsilon^2}2\ \le\ C_{0u}(W_{\epsilon,5})\ \le\ \tfrac12\log5-\epsilon\log\varphi .$$
   So the decrease is linear, which answers gemini's open question 3, and the first-order slope lies in $[\log\varphi,1]=[0.6942,1]$. At $\epsilon=1/100$:
   $$1.151014\le C_{0u}(W_{1/100,5})\le1.154022 .$$
   The lower end improves the previous best lower bound, which was codex Dec. 7: $(1-\epsilon)^2\frac12\log5\approx1.1379$ from the same code with reveal-only decoding.

6. **[proved, computer-assisted]** *(Obstruction to improving the slope with Forney.)* The first-order Forney slope of a code $I\subseteq\mathbb Z_5^n$ is
   $$\kappa(I)=\frac1{2n|I|}\sum_{c,i,\pm}\log N(c\pm e_i).$$
   Over the following families its minimum is exactly $1$:
   - all 10 maximum independent sets of $C_5^{\boxtimes2}$;
   - all 108 $\mathbb Z_5$-linear independent sets of size 25 in $C_5^{\boxtimes4}$.

   For maximum codes of $C_5^{\boxtimes2}$, the LM (Csiszár–Körner–Hui) bound at the uniform law has the same slope.

7. **[conjectural]** The first-order slope of $C_{0u}(W_{\epsilon,5})$ at $\epsilon=0$ is $1$, so $\Theta^\circ$ is not first-order tight on the noisy pentagon.

## Details

**Forney's bound.** For any input law $P$ on $\mathcal X^t$,
$$C_{0u}(W)\ge\frac1t\sum_{y}(PW^{\otimes t})(y)\log\frac1{P(S_y)},\qquad S_y=\{x:W^{\otimes t}(y\mid x)>0\}.$$
This is Forney's 1968 random-coding bound with the erasures-only decoder, as written in BLS 2014, eq. (10). It is also used in [2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md](2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md). Maximal versus average erasure probability does not matter, by expurgation.

**Claim 1.** Take $P$ uniform on $I$. Since $I$ is independent, an output $y\in I$ is produced inside $I$ only by $c=y$, and $S_y\cap I=\{y\}$. Its contribution is $\frac{1-\epsilon}{|I|}\log|I|$, and there are $|I|$ such outputs.

An output $y\notin I$ is produced exactly by its $k_y$ neighbours in $I$, each with probability $\epsilon/d$. Hence
$$(PW)(y)=\frac{\epsilon k_y}{d|I|},\qquad P(S_y)=\frac{k_y}{|I|}.$$
Counting edges gives $\sum_{y\notin I}k_y=d|I|$. Summing the contributions:
$$F_I=(1-\epsilon)\log|I|+\sum_{y\notin I}\frac{\epsilon k_y}{d|I|}\log\frac{|I|}{k_y}=\log|I|-\frac{\epsilon}{d|I|}\sum_{y\notin I}k_y\log k_y .$$
The function $k\mapsto k\log k$ is strictly convex, with $0\log0=0$. Jensen's inequality over the $N-|I|$ outside vertices gives
$$\sum_{y\notin I} k_y\log k_y\ge d|I|\log\frac{d|I|}{N-|I|},$$
with equality iff $k_y$ is constant. Substituting gives the inequality and the equality case.

**Claim 2 (self-contained re-derivation).** Let $V=\operatorname{supp}W$. Join $(x,y)\ne(x',y')$ in $G^\circ$ iff $x\ne x'$, $W(y'\mid x)>0$ and $W(y\mid x')>0$.

*Code-level orthogonality.* Fix a strict code $(f,g)$ and let $\mathcal P=\{(m,y^n):g(y^n)=m,\ W^n(y^n\mid f(m))>0\}$. Take distinct pairs $(m,y^n),(m',\tilde y^n)\in\mathcal P$. Some coordinate $i$ makes the single-letter vertices $(f(m)_i,y_i)$ and $(f(m')_i,\tilde y_i)$ distinct and non-adjacent:
- If $m=m'$, take a coordinate where the two outputs differ.
- If $m\ne m'$, then $g(\tilde y^n)=m'$ forces $W(\tilde y_i\mid f(m)_i)=0$ at some $i$. At that $i$, $\tilde y_i\ne y_i$, and adjacency fails.

Let $(c,\{a_v\})$ be an orthonormal representation of $G^\circ$, meaning unit vectors with $a_v\perp a_{v'}$ on distinct non-adjacent pairs. The tensor vectors $\bigotimes_i a_{(f(m)_i,y_i)}$ for pairs in $\mathcal P$ are then orthonormal. Bessel's inequality against $c^{\otimes n}$ gives $\sum_{\mathcal P}\prod_i w(f(m)_i,y_i)\le1$ with $w_v=\langle c,a_v\rangle^2$. The standard change of measure plus Hoeffding argument then shows $C_{0u}\le\max_x\sum_yW(y\mid x)\log\frac{W(y\mid x)}{w(x,y)}$, with exponential strong converse (gemini Dec. 6, (1)–(2)).

*Representation.* Let $(h,\{v_x\})$ be an orthonormal representation of $G$ with $\langle h,v_x\rangle^2\ge1/\vartheta$. Lovász's definition gives one. Put
$$a_{(x,x)}=\sqrt{1-\beta}\,v_x\oplus\sqrt\beta\,e_x,\qquad a_{(x,y)}=0\oplus e_y\ \ (y\sim x),\qquad c=\sqrt{1-\gamma}\,h\oplus\sqrt{\gamma/N}\,\mathbf 1 .$$
I checked the four non-adjacency cases independently:
- Same row: the $e$ parts are orthogonal.
- Two diagonal vertices: they are non-adjacent iff $x\not\sim_G x'$, and then $v_x\perp v_{x'}$.
- A diagonal and an off-diagonal vertex: the inner product is $\sqrt\beta\,[y'=x]$, and $y'=x$ makes the two vertices adjacent.
- Two off-diagonal vertices: the inner product is $[y=y']$, and a shared column makes them adjacent.

Optimizing $\beta$ by Cauchy–Schwarz and setting $\gamma=N\epsilon/(N-\vartheta)\le1$ gives
$$w(x,x)\ge(1-\epsilon)/\vartheta,\qquad w(x,y)=\epsilon/(N-\vartheta).$$
Each row divergence then equals the stated bound. I found no error in gemini's Claims 1 and 3 (primal half).

**Claim 3.** Since $|I|=\alpha$ and the outside vertices have constant count $\lambda$, edge counting gives $\lambda(N-\alpha)=d\alpha$. Claim 1 with $|I|=\alpha$ and Claim 2 with $\vartheta=\alpha$ give equal lower and upper bounds. Gemini's $\Theta^\circ$ lies between them, by its own Claim 1, so it equals the common value.

**Claim 4.** For $d$-regular $G$, Lovász [L79, Thm. 9] gives $\vartheta(G)\le N(-\tau)/(d-\tau)$. If $\alpha$ attains this ratio, then $\alpha=\vartheta$. The equality case of the ratio bound states that every vertex outside a maximum independent set has exactly $-\tau$ neighbours in it [GM15, §2.4].

The listed values are:
- $KG(n,k)$: star $I$, $\alpha=\vartheta=\binom{n-1}{k-1}$ [L79, Thm. 13], $\lambda=\binom{n-k-1}{k-1}$.
- $K_m\square K_m$: perfect graph, with a diagonal transversal as $I$, $\lambda=2$.
- Schläfli graph: srg$(27,16,10,8)$ with spectrum $16,4,-2$, so the ratio bound is $3=\alpha$ and $\lambda=2$.

All of these counts are re-verified directly by the script below, including $\alpha$ by brute force where $N\le40$.

Every pair of vertices at distance $\le2$ shares an output. So diameter 2 means the confusability graph of $W_\epsilon(G)$ is complete, and $C_0=0$.

For $C_{0u}<C$: every row of $W_\epsilon(G)$ is a permutation of $(1-\epsilon,\epsilon/d,\dots,\epsilon/d)$, and every column sums to $1$. So the channel is weakly symmetric, and $C(W_\epsilon(G))=\log N-h_2(\epsilon)-\epsilon\log d$. This is strictly convex in $\epsilon$. At $\epsilon_0=1-\alpha/N$ it equals the line, with equal derivative, by gemini's tangency computation. So $C$ lies strictly above the line for $\epsilon<\epsilon_0$.

**Claim 5.** Use the Shannon code $\{(k,2k)\}\subset\mathbb Z_5^2$ with $P$ uniform on it. All 25 outputs fall into two types:
- the 5 codewords, each compatible with one codeword;
- the remaining 20 outputs, each compatible with exactly two codewords.

This is exhaustive and checked in the script. It is also forced by counting: $5\cdot9=45=5+2\cdot20$. A codeword's output is clean iff no coordinate moved, which has probability $(1-\epsilon)^2$. Hence the two-letter Forney value is
$$\tfrac12[\log5-(1-(1-\epsilon)^2)]=\tfrac12\log5-\epsilon+\tfrac{\epsilon^2}{2}.$$

The upper bound is Claim 2 with $\vartheta(C_5)=\sqrt5$. Note that
$$\log\frac{5-\sqrt5}{2}-\tfrac12\log5=\log\frac{\sqrt5-1}{2}=-\log\varphi .$$

**Claim 6.** For a code $I\subseteq\mathbb Z_5^n$, a single shift of $c$ at coordinate $i$ by $\pm1$ is compatible with $c$ and with exactly those $c'\in I$ that satisfy $c'_i=c_i\pm2$ and $c'_j\in N[c_j]$ for $j\ne i$. Expanding the $t$-letter Forney value to first order in $\epsilon$ gives $\tfrac1n\log|I|-\epsilon\kappa(I)+O(\epsilon^2)$.

For the LM bound, note that every non-clean output of the 2-letter Shannon code has a support of size 2. So $H(X\mid Y)\le\Pr[\text{non-clean}]$ for any admissible joint law. Hence the LM value is at most $\tfrac12(\log5-\Pr[\text{non-clean}])$, which is the Forney value.

## Verification

```sh
python3 -B attempts/zero-undetected-error-capacity/code/equitable_exact_c0u.py   # prints ALL OK, ~4 s
```

What the script does:
- **Test graphs.** For 9 graphs ($KG(5,2)$, $KG(6,2)$, $KG(7,2)$, $KG(7,3)$, $KG(8,3)$, rook's graphs $3\times3$ to $5\times5$, and Schläfli), it checks exactly:
  - regularity, independence of $I$, and $|I|=\alpha$ by branch and bound where $N\le40$;
  - constant $\lambda$ with $\lambda=d|I|/(N-|I|)$;
  - diameter $\le2$, which gives $C_0=0$.
- **Forney evaluation.** It evaluates the Forney sum directly from the definition, with exact rational transition probabilities, at 4 noise levels including the endpoint $\epsilon=1-\alpha/N$. It compares the result with the closed form and with the Claim 2 bound at $\vartheta=\alpha$, to agreement $10^{-12}$.
- **Pentagon.** It checks the 1/2 support structure and the exact two-letter Forney value at 4 noise levels.
- **Slopes.** It enumerates the slope families of Claim 6.

What it does not do:
- It does not compute $\vartheta$. The values $\vartheta=\alpha$ are cited ([L79] for Kneser graphs, perfectness for rook's graphs, the ratio bound for Schläfli).
- It does not certify the general theorems, which are proved above.

There is no Lean formalization. I re-derived gemini Dec. 6 Claim 1 and the primal half of Claim 3 (the only parts used) and found them correct. The dual half and the other gemini claims were not re-checked.

## Dead ends

1. **Beating slope 1 on the pentagon with structured codes.** Every maximum code of $C_5^{\boxtimes2}$ has $N=2$ at every single shift. The reason is that a maximum code of $C_5^{\boxtimes2}$ is a dominating set: $5\cdot9>25$, and every non-codeword sees exactly two codewords.
   - Twisted products $\{(x,y):x\in I_1,\ y\in I_2(x)\}$ in $C_5^{\boxtimes4}$ do not help. A first-block shift is always compatible with at least one codeword in the competing fibre, again because every $I_2(x'')$ dominates.
   - Linear $[4,2]$ codes give slopes $1$ or $\log_2 3$ only.

   Codes at rate exactly $\frac12\log5$ therefore seem to be stuck at slope 1. Codes slightly below that rate would need a rate deficit $o(\epsilon)$, which no fixed code provides.
2. **Closing the slope gap from above.** The fibre argument (fibres $I_a$ of coordinate $i$, with $I_a\cup I_{a+1}$ independent) shows the following for a code of size close to $\Theta^n$. At most a fraction $\frac53(5^{-1/2}-\frac25)\approx0.079$ of codewords have no "$i$-neighbour" (a codeword agreeing up to adjacency off coordinate $i$) — this is a heuristic estimate. That bounds the single-shift Forney slope of near-maximum codes from below, but says nothing about the operational capacity. Real codes see about $\epsilon n$ shifts per block, so no converse with slope above $\log\varphi$ was obtained. Claim 7 stays conjectural.
3. **Non-equitable graphs.** For a $d$-regular $G$ with $\alpha=\vartheta$ but no equitable maximum independent set, Claim 1 shows that the one-letter Forney value is strictly below the $\Theta^\circ$ bound. I did not find an example where multi-letter codes close this gap.

## What remains open

- The frozen computability `Statement`.
- The first-order slope on the noisy pentagon (Claim 7).
- Exact $C_{0u}(W_\epsilon(G))$ for $\epsilon>1-\alpha/N$ on the graphs of Claim 4.
- Whether every equitable graph with $\alpha=\vartheta$ is Hoffman-tight.

## References and novelty check

- Prior attempts consulted: all ten files in `attempts/zero-undetected-error-capacity/` dated 2026-12-01 to 2026-12-07. The most relevant are gemini Dec. 6 (the $\Theta^\circ$ converse; open question 3) and codex Dec. 7 (pentagon gap; operational bounds).
- Searches: "zero-undetected-error capacity exact value graph noise channel Kneser / Petersen / Lovász theta" and "erasures-only capacity zero undetected error 2024–2026 arXiv". The newest related item found is arXiv:2604.17964, *Mismatch capacity under stochastic decoding* (2026). From its abstract-level description, it identifies the stochastic-decoding erasures-only capacity with $C_{0u}$ and does not compute graph-channel values. I did not read it in full.
- Neither BLS 2014, Csiszár–Narayan 1995, nor Ahlswede–Cai–Zhang 1996 determines $C_{0u}$ for a channel with cycles in its bipartite graph, $C_0=0$ and $C_{0u}<C$, other than via the factorization or acyclicity criteria. The Claim 4 channels satisfy neither criterion. I found no exact value of this kind in the literature or in prior attempts.
- [F68] G. D. Forney, "Exponential error bounds for erasure, list, and decision feedback schemes," *IEEE Trans. Inf. Theory*, 14(2):206–220, 1968.
- [BLS14] C. Bunte, A. Lapidoth, A. Samorodnitsky, "The zero-undetected-error capacity approaches the Sperner capacity," *IEEE Trans. Inf. Theory*, 60(7):3825–3833, 2014.
- [L79] L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, 25(1):1–7, 1979 (Thms. 9, 13).
- [GM15] C. Godsil, K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Cambridge Univ. Press, 2015, §2.4 (ratio bound and its equality case).
