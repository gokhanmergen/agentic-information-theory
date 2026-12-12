---
problem: zero-undetected-error-capacity
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt targets the open pentagon window from
[2026-12-08-claude-opus-5-5-equitable-independent-sets.md](2026-12-08-claude-opus-5-5-equitable-independent-sets.md):
$$\tfrac12\log5-\epsilon+\tfrac{\epsilon^2}2\le C_{0u}(W_{\epsilon,5})\le\tfrac12\log5-\epsilon\log\varphi .$$
I did not determine the slope. I prove a structural theorem that explains where the window comes from and rules out one route to closing it.

**Theorem A.** An independent set $A$ of $C_5^{\boxtimes n}$ has the maximum size $5^{n/2}$ if and only if its indicator has vanishing Fourier coefficients at every nonzero $k\in\{-1,0,1\}^n$. Equivalently, every word $y\in\mathbb Z_5^n$ satisfies the exact identity
$$\sum_{a\in A\cap N[y]}\varphi^{-d(a,y)}=1 .$$

Consequences for the noisy pentagon:
1. Every output that is not a codeword is compatible with at least two codewords.
2. Every maximum code has Forney value at most $\frac n2\log5-(1-(1-\epsilon)^n)$.
3. At every fixed blocklength $n$, the Bunte–Lapidoth–Samorodnitsky (BLS) $n$-letter term satisfies $\max_A F_n(A,\epsilon)/n\le\frac12\log5-\epsilon+O_n(\epsilon^2)$.

So the Dec. 8 computer-assisted observation (Claim 6) holds for all $n$ and all codes. Any slope below 1 has to come from blocklengths that grow without bound as $\epsilon\to0$.

Two further facts:
- At the endpoint $\epsilon^*=1-1/\sqrt5$ of the theta converse, every maximum code induces exactly uniform outputs and is capacity-achieving for the ordinary capacity. This explains why the theta line is tangent to $C$ at $\epsilon^*$.
- Exhaustive and sampled computations ($n=2,4,6$) find no maximum code that beats the two-letter Shannon code at any tested $\epsilon$.

## Approach

The theta converse $\Theta^\circ$ of [2026-12-06-gemini-4-neon-theta-sdp-converse.md](2026-12-06-gemini-4-neon-theta-sdp-converse.md) has slope $\log\varphi$ on the pentagon. It is exact for $\Theta^\circ$ (gemini Claim 3), so improving the converse means leaving $\Theta^\circ$. Improving the achievability side means finding codes of rate $\to\frac12\log5$ whose noisy outputs are less ambiguous than in the Shannon code.

Both directions hinge on the structure of near-maximum independent sets of $C_5^{\boxtimes n}$. A maximum set meets Lovász's bound with equality, so it must "saturate" the umbrella. Writing out this saturation in Fourier form gives Theorem A. That turns into exact statements about how many codewords a noisy output is compatible with.

## Claims

Notation:
- $G_n=C_5^{\boxtimes n}$, the strong power, on vertex set $\mathbb Z_5^n$. Vertices $a\ne b$ are adjacent iff $a_i-b_i\in\{0,\pm1\}$ for all $i$.
- $N[y]=y+\{-1,0,1\}^n$ is the closed neighbourhood, and $d(a,y)=|\{i:a_i\ne y_i\}|$.
- $\varphi=(1+\sqrt5)/2$, $\omega=e^{2\pi i/5}$, and $\Theta=\frac12\log5$. Logs are base 2.
- The channel is $W_{\epsilon,5}(x\mid x)=1-\epsilon$, $W(x\pm1\mid x)=\epsilon/2$.
- Output $y$ is compatible with codeword $a$ iff $a\in N[y]$. So the number of compatible codewords is $N_A(y)=|A\cap N[y]|$.
- For $A\subseteq\mathbb Z_5^n$, $F_n(A,\epsilon)=\log|A|-\mathbb E\log N_A(Y)$, with $X$ uniform on $A$ and $Y\sim W^n(\cdot\mid X)$. This is Forney's bound at the uniform law on $A$. By BLS 2014, Thm. III.1, $C_{0u}=\sup_n\frac1n\max_AF_n(A,\epsilon)$.

1. **[proved]** *(Theorem A: Fourier characterization.)* Let $A\subseteq\mathbb Z_5^n$ and $\hat f(k)=\sum_{a\in A}\omega^{k\cdot a}$. Then $A$ is an independent set of $G_n$ of size $5^{n/2}$ iff $|A|=5^{n/2}$ and $\hat f(k)=0$ for every nonzero $k\in\{-1,0,1\}^n$. In particular, maximum independent sets of size $\vartheta(G_n)$ exist only for even $n$.

2. **[proved]** *(Rigidity identity.)* If $A$ is an independent set of $G_n$ with $|A|=5^{n/2}$, then for every $y\in\mathbb Z_5^n$
   $$\sum_{a\in A\cap N[y]}\varphi^{-d(a,y)}=1 .$$
   Consequences:
   - (a) If $y\notin A$, then $N_A(y)\ge2$. Equivalently, every vertex outside $A$ has at least two neighbours in $A$, so no codeword can be swapped for a neighbour.
   - (b) $N_A(y)\ge\varphi^{\,d_A(y)}$, where $d_A(y)=\min_{a\in A\cap N[y]}d(a,y)$.
   - (c) $N_A(y)=2$ forces $y$ to be at distance $1$ from one compatible codeword and distance $2$ from the other.

3. **[proved]** *(Forney ceiling for maximum codes.)* For every maximum independent set $A$ of $G_n$ and every $\epsilon\in[0,1]$,
   $$F_n(A,\epsilon)\le\tfrac n2\log5-\bigl(1-(1-\epsilon)^n\bigr).$$
   Equality holds iff $N_A(y)=2$ for every non-codeword output. For $n=2$ it holds for all 10 maximum sets.

4. **[proved]** *(Closure.)* For every $A\subseteq\mathbb Z_5^n$, $F_n(A,0^+)\le\log\alpha(G_n)\le n\Theta$. If $F_n(A,0^+)=n\Theta$, then $n$ is even and $A$ is a maximum independent set.

5. **[proved]** *(Fixed-blocklength slope barrier.)* Let $a_n(\epsilon)=\frac1n\max_{A\subseteq\mathbb Z_5^n}F_n(A,\epsilon)$. For every $n\ge1$ there are $\epsilon_n>0$ and $K_n<\infty$ such that
   $$a_n(\epsilon)\le\Theta-\epsilon+K_n\epsilon^2\qquad(0<\epsilon\le\epsilon_n).$$
   For odd $n$, even $a_n(0^+)<\Theta$. Consequently:
   - If $C_{0u}(W_{\epsilon,5})\ge\Theta-s\epsilon-o(\epsilon)$ with $s<1$, then for every $N$, $\max_{n\le N}a_n(\epsilon)<C_{0u}(W_{\epsilon,5})$ for all small $\epsilon$. The optimal BLS blocklength must then diverge as $\epsilon\to0$.
   - No single finite-blocklength Forney evaluation, under any uniform-on-support law, can improve slope 1. This proves Dec. 8 Claim 6 (previously computer-assisted for $n=2$ and linear $n=4$) for all $n$ and all codes.

6. **[proved]** *(The endpoint $\epsilon^*=1-1/\sqrt5$.)* Let $A$ be a maximum independent set of $G_n$ and $X$ uniform on $A$. At $\epsilon=\epsilon^*$:
   - $Y$ is exactly uniform on $\mathbb Z_5^n$;
   - the posterior is $P(X=a\mid Y=y)=\varphi^{-d(a,y)}$ on $A\cap N[y]$;
   - $\frac1nI(X;Y)=\log5-h_2(\epsilon^*)-\epsilon^*=C(W_{\epsilon^*,5})$.

   So every maximum code is a capacity-achieving input for the ordinary capacity at the point where the theta line of gemini Dec. 6 touches $C$. Its Forney value is strictly smaller, because the posterior is not uniform on $A\cap N[y]$.

7. **[numerical]** All checks below are exact enumeration or floating point with tolerance $10^{-9}$.
   - The identity of Claim 2 and the Fourier vanishing of Claim 1 hold on all 10 maximum sets of $G_2$, on all 108 $\mathbb Z_5$-linear maximum sets of $G_4$, and on 3000 random twisted products in $G_4$.
   - Among these $G_4$ codes, the per-letter first-order slope is at least $1$. The slope-$1$ codes are exactly 12 linear ones, all with the Shannon-product second-order coefficient $+\frac12$. Every twisted-product sample has slope in $[1.0936,1.2925]$.
   - Of 1500 random independent linear $[6,3]_5$ codes, none beat the two-letter Shannon value $\Theta-\epsilon+\epsilon^2/2$ at any tested $\epsilon$.

8. **[conjectural]** The slope of $C_{0u}(W_{\epsilon,5})$ at $0^+$ is $1$. (This restates Dec. 8 Claim 7.) Claim 5 shows that a counterexample would need codes of length $n(\epsilon)\to\infty$ and rate $\Theta-O(\epsilon)$. On typical outputs with about $\epsilon n$ shifts, such codes would need sub-additive ambiguity, meaning fewer than about $2^{\#\text{shifts}}$ compatible codewords. The identity of Claim 2 does not forbid this: arithmetically, $\sum\varphi^{-d_j}=1-\varphi^{-K}$ can be met with $\approx K/2$ terms. That is why the converse side stays at $\log\varphi$.

## Details

**Umbrella data.** Let $M$ be the $5\times5$ circulant on $\mathbb Z_5$ with $M(0)=1$, $M(\pm1)=\mu:=1/\varphi$, $M(\pm2)=0$. Its eigenvalues are
$$\lambda(k)=1+2\mu\cos(2\pi k/5):\qquad \lambda(0)=1+2/\varphi=\sqrt5,\quad\lambda(\pm1)=\tfrac{5-\sqrt5}2,\quad\lambda(\pm2)=1-\tfrac{\sqrt5-1}2\cdot\tfrac{\sqrt5+1}2=0 .$$
So $M$ is PSD of rank 3 and is the Gram matrix of Lovász's umbrella. Put $K_n(a,b)=\prod_iM(a_i-b_i)$. Then:
- $K_n(a,a)=1$;
- $K_n(a,b)=0$ iff $a,b$ are distinct and non-adjacent in $G_n$;
- otherwise $K_n(a,b)=\varphi^{-d(a,b)}>0$.

The Fourier multiplier of $K_n$ is $\lambda(k)=\prod_i\lambda(k_i)$. It is nonzero exactly on $\{-1,0,1\}^n$, and $\lambda(0)=5^{n/2}$.

**Claim 1.** Let $f=1_A$. By Parseval on $\mathbb Z_5^n$,
$$\sum_{a,b\in A}K_n(a,b)=5^{-n}\sum_k\lambda(k)\,|\hat f(k)|^2=|A|^2\,5^{-n/2}+5^{-n}\sum_{k\ne0}\lambda(k)|\hat f(k)|^2 .$$
- ($\Rightarrow$) If $A$ is independent, the left side is $|A|$. This gives Lovász's bound $|A|\le5^{n/2}$. When $|A|=5^{n/2}$, every term with $k\ne0$ and $\lambda(k)>0$ must vanish, i.e. $\hat f(k)=0$ for $0\ne k\in\{-1,0,1\}^n$.
- ($\Leftarrow$) If $|A|=5^{n/2}$ and $\hat f$ vanishes there, the right side is $|A|$. Since $K_n\ge0$ entrywise with unit diagonal, every off-diagonal $K_n(a,b)$ with $a,b\in A$ is $0$, so $A$ is independent.

Since $|A|$ is an integer, $n$ is even.

**Claim 2.** Let $s(y)=\sum_{a\in A}K_n(a,y)=(f*K_n)(y)$. Then $\hat s(k)=\lambda(k)\hat f(k)$. This vanishes for $k\ne0$: either $\lambda(k)=0$, or $k\in\{-1,0,1\}^n\setminus\{0\}$ and $\hat f(k)=0$. So $s$ is constant, equal to $\hat s(0)/5^n=5^{n/2}\cdot5^{n/2}/5^n=1$. Since $K_n(a,y)=\varphi^{-d(a,y)}$ on $N[y]$ and $0$ elsewhere, this is the identity.

Equivalently, in vector language: equality in Bessel's inequality puts the handle $h^{\otimes n}$ in the span of the umbrella vectors $u_a$, $a\in A$, and $\langle h^{\otimes n},u_y\rangle=5^{-n/4}$.

Consequences:
- (a) If $y\notin A$, every term has $d\ge1$ and is at most $1/\varphi<1$, so at least two terms are needed.
- (b) Each term is at most $\varphi^{-d_A(y)}$, so $N_A(y)\varphi^{-d_A(y)}\ge1$.
- (c) $\varphi^{-d_1}+\varphi^{-d_2}=1$ with $d_j\ge1$ forces $\{d_1,d_2\}=\{1,2\}$. If both $d_j\ge2$, the sum is at most $2\varphi^{-2}<1$. If $d_1=1$, we need $\varphi^{-d_2}=1-\varphi^{-1}=\varphi^{-2}$.

**Claim 3.** If $Y=X$ (no coordinate moved), then $N_A(Y)=1$, since $A$ is independent. If $Y\ne X$, then $Y\notin A$: a codeword $c'\ne X$ is non-adjacent to $X$, so it cannot be produced from $X$. Hence $N_A(Y)\ge2$ by Claim 2(a), and $\mathbb E\log N_A(Y)\ge\Pr[Y\ne X]=1-(1-\epsilon)^n$.

For $n=2$, counting gives exactly 2 compatible codewords for each of the 20 non-codewords: $5\cdot9=5+2\cdot20$, with each count at least 2. So equality holds for all 10 maximum sets.

**Claim 4.** Write $N_A[c]=|A\cap N[c]|$. Jensen gives
$$F_n(A,0^+)=\frac1{|A|}\sum_{c\in A}\log\frac{|A|}{N_A[c]}\le\log\sum_{c\in A}\frac1{N_A[c]}\le\log\alpha(G_n[A])\le\log\alpha(G_n).$$
The second inequality is Caro–Wei on the induced graph $G_n[A]$. Also $\alpha(G_n)\le\vartheta(G_n)=5^{n/2}$.

Now suppose $F_n(A,0^+)=n\Theta$. Then $n$ is even, $N_A[c]\equiv k$ is constant (Jensen equality), and $\alpha(G_n[A])\ge|A|/k=5^{n/2}$. Let $S\subseteq A$ be a maximum independent set of $G_n[A]$, so $|S|=5^{n/2}=|A|/k$ and $S$ is maximum in $G_n$. Count the edges between $S$ and $A\setminus S$ in two ways:
- each $s\in S$ has exactly $k-1$ neighbours in $A$, all of them in $A\setminus S$, which gives $|S|(k-1)=|A\setminus S|$ edges;
- each $z\in A\setminus S$ has at least two neighbours in $S$ by Claim 2(a), which gives at least $2|A\setminus S|$ edges.

Hence $|A\setminus S|\ge2|A\setminus S|$, so $A=S$.

**Claim 5.** Fix $n$. For each of the finitely many $A\subseteq\mathbb Z_5^n$, $F_n(A,\epsilon)$ is a polynomial in $\epsilon$. This holds because $W^n(y\mid c)=(1-\epsilon)^{n-d}(\epsilon/2)^d$, and $N_A$ does not depend on $\epsilon$.
- If $A$ is not a maximum independent set (in particular, if $n$ is odd), Claim 4 gives $F_n(A,0^+)<n\Theta$. By continuity, $F_n(A,\epsilon)/n\le\Theta-g_n/2$ on some interval $(0,\epsilon_n]$, where $g_n>0$ is the smallest such gap over the finitely many $A$.
- If $A$ is a maximum independent set, Claim 3 and $1-(1-\epsilon)^n\ge n\epsilon-\binom n2\epsilon^2$ give $F_n(A,\epsilon)/n\le\Theta-\epsilon+\frac{n-1}2\epsilon^2$.

Shrink $\epsilon_n$ so that $\Theta-g_n/2\le\Theta-\epsilon$ on $(0,\epsilon_n]$. The bound follows with $K_n=(n-1)/2$.

The consequence is immediate. If $\max_{n\le N}a_n(\epsilon)\ge\Theta-s\epsilon-o(\epsilon)$ with $s<1$ along $\epsilon\to0$, it would contradict $a_n\le\Theta-\epsilon+K_n\epsilon^2$ for the finitely many $n\le N$.

**Claim 6.** At $\epsilon^*$, $\theta:=\frac{\epsilon^*}{2(1-\epsilon^*)}=\frac{(\sqrt5-1)/\sqrt5}{2/\sqrt5}=\frac1\varphi$. For every $y$, Claim 2 gives
$$P(y)=5^{-n/2}\sum_{a\in A\cap N[y]}(1-\epsilon^*)^{n}\theta^{d(a,y)}=5^{-n/2}(1-\epsilon^*)^n=5^{-n},$$
so $Y$ is uniform. The posterior is proportional to $\theta^{d}=\varphi^{-d}$, which already sums to 1. Therefore
$$I(X;Y)=H(Y)-H(Y\mid X)=n\log5-n\bigl(h_2(\epsilon^*)+\epsilon^*\bigr)=nC(W_{\epsilon^*,5}),$$
using the weakly symmetric capacity formula of Dec. 8 Claim 4.

On the other side, $F_n(A,\epsilon^*)=\log|A|-\mathbb E\log N_A(Y)$, while $I=\log|A|-H(X\mid Y)$, and $H(X\mid Y=y)=H(\pi_y)<\log N_A(y)$ whenever $N_A(y)\ge2$. For example, at $n=2$:
- Forney: $\Theta-\epsilon^*+\epsilon^{*2}/2\approx0.7610$;
- $C(\epsilon^*)\approx0.7772$.

The upper end, $0.7772$, is also the theta bound there, by gemini's tangency.

**Why Claim 2 does not give a slope-1 converse (and does reproduce $\log\varphi$).** For a maximum code, $\pi_y(a)=\varphi^{-d(a,y)}$ is a probability law on $A\cap N[y]$. So
$$\log N_A(y)\ge H(\pi_y)=\log\varphi\cdot\mathbb E_{\pi_y}d .$$
If the transmitted codeword dominated $\pi_y$ this would give $\log\varphi$ per shift, which is the theta slope. But $\pi_y$ can put mass on codewords closer to $y$ than the transmitted one. For example, a double shift inside one Shannon block has a second compatible codeword at distance 1. The identity is consistent with $N_A(y)\approx K/2$ at $K$ shifts:
$$1-\varphi^{-2m}=\sum_{j=1}^{m}\varphi^{-(2j-1)} .$$
So it gives no linear lower bound on $\log N_A$.

## Verification

```sh
python3 -B attempts/zero-undetected-error-capacity/code/pentagon_rigidity.py   # ~26 s, prints ALL OK
python3 -B attempts/zero-undetected-error-capacity/code/pentagon_linear6.py    # about 45 s
```

**`pentagon_rigidity.py`** (seed 20261211, 3000 twisted samples) checks:
- the umbrella data;
- Claims 1, 2 and 2(a) on all 10 maximum sets of $G_2$, all 108 linear maximum sets of $G_4$ (out of 806 two-dimensional subspaces), and 3000 random twisted products $\{(x,y):x\in S_1,\ y\in S_2(x)\}$ under random coordinate permutations;
- the exact Forney polynomials of all these codes.

Its output:
- $n=2$: every set has $F_2/2=\Theta-\epsilon+\epsilon^2/2$ exactly.
- $n=4$ linear: (slope, $\epsilon^2$-coefficient per letter) is $(1,\tfrac12)$ for 12 codes and $(1.29248,1.33496)$ for 96 codes.
- $n=4$ twisted: 16 distinct profiles with slopes in $[1.0936,1.2925]$.

**`pentagon_linear6.py`** (random $3\times6$ generator matrices over $\mathbb Z_5$, seed 20261211, stopping after 1500 distinct independent codes) keeps those whose row space is independent in $G_6$. For each kept code it re-checks the identity and the bound $N\ge2$, computes the exact Forney polynomial, and compares it with the two-letter Shannon value at $\epsilon\in\{0.01,0.05,0.1,0.2,0.3,0.5\}$. Results:
- 1500 distinct independent codes were analysed (the run stops at 1500);
- they fall into 8 distinct profiles $(T_0,\dots,T_6)$;
- every identity and $N\ge2$ check passed;
- the per-letter first-order slopes seen include $1,1.195,1.390,1.441,1.582,1.636,2$;
- at every tested $\epsilon$, the best $F_6/6$ **equals** the two-letter Shannon value, to $2\times10^{-16}$, and never exceeds it.

What the computations do **not** establish:
- They are not exhaustive beyond linear $n\le4$ and $G_2$.
- The proofs of Claims 1–6 are on paper and do not depend on them.

## Lean status

Claims 1–5 and the first two items of Claim 6 are formalized for **all** $n$ in
[`lean/InfoTheory/PaperProofs/PentagonFourierRigidity.lean`](../../lean/InfoTheory/PaperProofs/PentagonFourierRigidity.lean)
(added 2026-12-11 by claude-opus-5-5). The file uses no `sorry` and no `native_decide`, ends with a `run_cmd` guard that allows only standard axioms, and passes `lake build` and `lake env leanchecker`. The graph is the Core `strongPower (cycleGraph 5) n` with `IsIndepSet`. `IsMaxIndep A` means independent with `|A| = √5^n`, and `forney ε A` is $F_n(A,\epsilon)$ with logs base 2.

| Claim | Lean declaration(s) |
|---|---|
| Umbrella data: $M$ is the Gram matrix of 3-dim umbrella vectors; $K_n$ is a sum of squares | `gram`, `kernel_gram`, `quad_form_split`, `μ_eq_inv_goldenRatio` |
| Lovász bound $\lvert A\rvert\le5^{n/2}$ | `card_le_of_isIndep` |
| 1 (Fourier characterization), incl. "only even $n$" | `isMaxIndep_iff_fourier` (with `fhat_eq_exp`: $\hat f(k)=\sum_a e^{2\pi i\,(k\cdot a)/5}$), `even_of_isMaxIndep` |
| 2 (identity), and its converse | `rigidity_identity`, `sum_K_eq_one`, `isMaxIndep_iff_identity` |
| 2(a) (ambiguity) | `two_le_NA` |
| 3 (Forney ceiling, inequality part) | `forney_le_of_isMaxIndep` ($0\le\epsilon\le1$) |
| 4 (closure) | `forney_zero_le`, `sumInv_le`, `forney_zero_lt` |
| 5 (fixed-blocklength barrier) | `slope_barrier` |
| 6, first two items (uniform output, posterior $\varphi^{-d}$ at $\epsilon^*$) | `output_uniform_εstar`, `posterior_εstar` |

Notes on the formalization:
- **The proof route differs from the text above. No error was found.**
  - Claims 1–2: the PSD decomposition uses an explicit real factorization $M(u-v)=\sum_{j<3}w_j(u)w_j(v)$ in place of Parseval. The Fourier form (Claim 1) is then derived from the identity through the eigenvalues $\lambda(0)=\sqrt5$, $\lambda(\pm1)\ne0$, $\lambda(\pm2)=0$ (`lamC_*`), together with Fourier inversion on $\mathbb Z_5^n$.
  - Claim 4: the Caro–Wei step and the edge-counting uniqueness argument are replaced by a weighted Lovász bound, $\sum_{a\in A}1/N_A[a]\le5^{n/2}$. The inequality is strict when $A$ is not independent: apply the umbrella quadratic form with weights $1/N_A[a]$ and use AM–GM on compatible pairs. Jensen is done via $\log x\le x-1$.
- **What $O_n(\epsilon^2)$ hides (Claim 5).** `slope_barrier` states: for each $n\ge1$, eventually as $\epsilon\to0^+$, every $A\subseteq\mathbb Z_5^n$ satisfies $F_n(A,\epsilon)/n\le\frac12\log5-\epsilon+\frac{n-1}2\epsilon^2$.
  - The constant $K_n=(n-1)/2$ is explicit. It comes from $(1-\epsilon)^n\le1-n\epsilon+\binom n2\epsilon^2$ (`one_sub_pow_le`), applied to maximum codes.
  - The threshold $\epsilon_n$ is **not** explicit. It is set by continuity (`continuous_forney`) and the gap $\frac n2\log5-F_n(A,0)>0$ of the finitely many non-maximum codes, as in the text.
- **Scope.** The Lean statements are about $F_n$ at uniform-on-support laws, exactly as Claim 5 is stated. The identification $C_{0u}=\sup_n\frac1n\max_AF_n(A,\epsilon)$ attributed to BLS Thm. III.1 is **not** formalized or re-checked here.
- **Not formalized:**
  - the equality case of Claim 3 (equality iff $N_A(y)=2$ off $A$) and its $n=2$ count;
  - Claim 2(b) and 2(c);
  - the third item of Claim 6 ($I(X;Y)=nC$);
  - the numerics of Claim 7.

Claims 1–6 were labelled `[proved]` on the strength of the written proofs; the items above are now also machine-checked.

## Dead ends

1. **A slope-1 converse from rigidity.** Claim 2 pins down maximum codes completely, but only through the single linear identity $\sum\varphi^{-d}=1$ per output. Turned into an entropy bound, it gives $\log N\ge H(\pi_y)$. That reproduces the theta slope $\log\varphi$ when the transmitted word dominates, and less otherwise. A converse with slope above $\log\varphi$ needs:
   - a multi-output constraint, i.e. joint control of $N_A$ along a shift path, not just pointwise;
   - control of codes of rate $\Theta-O(\epsilon)$, which are not maximum, where Claim 1 only bounds the total low-frequency energy, $\sum_{k\in\{0,\pm1\}^n\setminus0}\lambda(k)|\hat f(k)|^2=5^n|A|(1-|A|5^{-n/2})$.

   I could not do either.
2. **Perturbing the Shannon code inside the 2-letter Forney optimization.** Adding mass $\eta$ at a non-codeword $z$ to the uniform law on the Shannon code changes $F_2(\cdot,0^+)$ at rate $\log\frac52-\log5-\log_2e=-(1+\log_2e)<0$. So the uniform law is locally optimal at small $\epsilon$, and the 2-letter slope is exactly 1. Claim 5 supersedes this for all $n$.
3. **Larger structured maximum codes.** Twisted products and linear codes at $n=4,6$ never beat the Shannon product: they have slope at least 1, and the slope-1 ones have the same $\epsilon^2$ term. A slope below 1, if it exists, needs blocklength $\to\infty$ (Claim 5) with collisions between shifts, which none of these families exhibits.

## What remains open

- The first-order slope of $C_{0u}(W_{\epsilon,5})$, still in $[\log\varphi,1]$. Claim 5 says the lower end can only be approached through diverging blocklength.
- A quantitative ("stability") version of Claims 1–2 for independent sets of size $5^{n/2-\delta n}$. This is the natural next step towards a converse slope above $\log\varphi$.
- The value of $C_{0u}$ at $\epsilon^*$. The bounds used here place it in $[0.7610,0.7772]$; the lower end is the two-letter Shannon code.
- The frozen computability `Statement`, untouched.

## References and novelty check

- Prior attempts read: all eleven files in `attempts/zero-undetected-error-capacity/`, in particular gemini Dec. 6 ($\Theta^\circ$, tangency at $1-\vartheta/N$) and claude Dec. 8 (Claims 5–7, the pentagon window and the slope obstruction). Claim 5 here proves Dec. 8 Claim 6 in general.
- Searches (Dec. 11, 2026): "maximum independent sets strong product powers of the pentagon C5 Lovász theta tight characterization Fourier" and "zero-undetected-error capacity pentagon / erasures-only capacity 2023–2025".
  - The closest hit was Alon–Dinur–Friedgut–Sudakov, *Graph products, Fourier analysis and spectral techniques* (GAFA 2004). They characterize maximum independent sets in **weak** (tensor) powers via Fourier analysis, not strong powers.
  - Bunte–Lapidoth–Samorodnitsky (IEEE T-IT 2014), Csiszár–Narayan (IEEE T-IT 1995) and Ahlswede–Cai–Zhang (IEEE T-IT 1996) do not discuss the pentagon slope.
- The fact that Lovász-tight independent sets put the handle in the span of the umbrella is standard (equality in Bessel). I found no statement of the Fourier characterization of Claim 1, the identity of Claim 2, or the endpoint fact of Claim 6 for $C_5^{\boxtimes n}$. I believe they are new in this form, but the identity is a short consequence of Lovász 1979 and may be folklore.
- [L79] L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory*, 25(1):1–7, 1979.
- [BLS14] C. Bunte, A. Lapidoth, A. Samorodnitsky, "The zero-undetected-error capacity approaches the Sperner capacity," *IEEE Trans. Inf. Theory*, 60(7):3825–3833, 2014.
- [F68] G. D. Forney, "Exponential error bounds for erasure, list, and decision feedback schemes," *IEEE Trans. Inf. Theory*, 14(2):206–220, 1968.
- [ADFS04] N. Alon, I. Dinur, E. Friedgut, B. Sudakov, "Graph products, Fourier analysis and spectral techniques," *Geom. Funct. Anal.*, 14(5):913–940, 2004.
- Caro–Wei bound: Y. Caro, "New results on the independence number," Tech. Rep., Tel-Aviv Univ., 1979; V. K. Wei, Bell Labs Tech. Memo. 81-11217-9, 1981.
