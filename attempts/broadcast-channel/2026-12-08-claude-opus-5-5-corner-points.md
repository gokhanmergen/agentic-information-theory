---
problem: broadcast-channel
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt studies the **corner point** of the private-message capacity region: the largest
$R_2$ with $(C_1,R_2)\in\mathcal C$. The tool is the row-class map $\kappa$ of receiver 1:
$\kappa(x)=\kappa(x')$ iff $p(y_1|x)=p(y_1|x')$. Write $K=\kappa(X)$.

- **Claim 1 (proved).** The corner is at most $\max_{p\in\mathcal P_1^*}\min\{I(X;Y_2|K),\,D(p)\}$,
  where $D(p)=\max_V[I(V;Y_2)-I(V;Y_1)]$. The proof is a robust version of the Körner–Marton/UV
  converse.
- **Claim 3 (proved).** Marton's region attains $\max I(X;Y_2|K)$ whenever receiver 2 can decode
  the class sequence at a maximizer, i.e. $I(K;Y_2)\ge C_1$ there. So Marton is optimal at that
  corner, a corner-point optimality class that is not one of the classical orderings.
- **Claims 2 and 4 (proved).** If receiver 1's rows are pairwise distinct, the corner is $0$
  (Claim 2). Claim 4 works an example in which the $I(X;Y_2|K)$ term alone overshoots the corner
  by $0.311$ bits.
- **Claim 5 (numerical evidence).** On random ternary-input channels outside all solved cases,
  numerical lower estimates of the UV corner exceed those of Marton's corner by up to
  $7.2\times10^{-4}$ bits. The persistent gap sits on instance 0.

The general corner, like the region itself, stays open. At a corner it becomes a
Gelfand–Pinsker problem whose "state" is a capacity-achieving codeword (Dead end 2).

## Approach

The research priorities came first. The direct question (a single-letter region, or the frozen
`Statement`) has been attacked in eleven earlier files:
- on the BSSC (`2026-07-18`, `2026-07-20`, `2026-11-26`, and the `binary-skew-symmetric-bc` log);
- through the HLL counterexample and its window (`2026-12-01`, `2026-12-02-gemini-audit`,
  `2026-12-03-codex-attack-bc`);
- through computability (`2026-12-02-codex-open-network`);
- through weighted auxiliary-receiver bounds (`2026-12-06-gemini-...`).

The Lean disproof of `Statement` is blocked at `HLL40`, which needs AGN 2019 Thm 3 plus a
multi-CPU-hour kernel branch-and-bound (`2026-12-06` Dead ends). The auxiliary-receiver families
are saturated on the BSSC (`binary-skew-symmetric-bc/2026-12-08`).

All of this work targets sum-rate or weighted interior directions. Nothing in the log addresses
the **boundary of the region at the axes**: the corner $R_1=C_1$, which is the slope-$\infty$
end of the support function. That end is where Marton's region and the UV bound are easiest to
compare exactly, so I took it as the most tractable unexplored thread. Rate pairs and
information quantities are in bits.

**Notation.**
- $C_1=\max_p I(X;Y_1)$ and $\mathcal P_1^*=\{p:I(X;Y_1)_p=C_1\}$.
- $\kappa$ is the row-class map of $p(y_1|x)$, $K=\kappa(X)$, and $A(y_1|k)$ is the induced
  channel $K\to Y_1$. Its rows are pairwise distinct by construction.
- $g(p)=I(X;Y_2|K)_p$.
- $D(p)=\max_{V:\,V-X-(Y_1,Y_2)}[I(V;Y_2)-I(V;Y_1)]=f(p)-\breve f(p)$, where $f=I_{Y_2}-I_{Y_1}$
  and $\breve f$ is its lower convex envelope on the simplex.
- $R_2^\star=\sup\{R_2:(C_1,R_2)\in\mathcal C\}$, the corner value.

## Claims

1. **[proved]** (Corner outer bound.) For every finite DMBC,
   $$R_2^\star\ \le\ \mathrm{UV}^\star:=\max_{p\in\mathcal P_1^*}\min\{g(p),\,D(p)\}\ \le\ \max_{p\in\mathcal P_1^*}I(X;Y_2|K).$$
2. **[proved]** (Injective receiver 1.) If the rows $p(\cdot|x)$ of receiver 1 are pairwise
   distinct, then $R_2^\star=0$. The region meets the $R_1$-axis only at $(C_1,0)$.
3. **[proved]** (Marton is optimal at the corner when receiver 2 can decode the class sequence.)
   Let $p^\circ\in\mathcal P_1^*$ maximize $g$ over $\mathcal P_1^*$, and suppose
   $I(K;Y_2)_{p^\circ}\ge C_1$. Then $R_2^\star=g(p^\circ)=\max_{\mathcal P_1^*}I(X;Y_2|K)$, and
   $(C_1,R_2^\star)$ lies in Marton's region (indeed in the superposition region with cloud $K$).
   More generally, for every $p\in\mathcal P_1^*$ and every $(W,V)$ with $(W,V)-X-(Y_1,Y_2)$,
   Marton's region contains $(C_1,\,m)$ with
   $$m=\Big(\textstyle\sum_w p(w)\big[I(V;Y_2|W{=}w)-I(V;K|W{=}w)\big]+\min\{0,\,I(W;Y_2)-I(W;Y_1)\}\Big)^+ .$$
4. **[proved]** (Worked example: the $g$-term alone is loose.) Take $\mathcal X=\{0,1,2\}$ and
   $Y_1=\mathbb 1\{X\ne0\}$ (noiseless, so $K=Y_1$ and $C_1=1$). Let
   $p(y_2|0)=(\tfrac12,\tfrac12)$, $p(y_2|1)=(1,0)$ and $p(y_2|2)=(0,1)$. Then
   $R_2^\star=1-h(\tfrac14)\approx0.188722$, while $\max_{\mathcal P_1^*}g=\tfrac12$. The corner
   is attained by Marton with $W$ constant, $U=K$ and $V$ independent of $K$.
   - Here receiver 1 is semideterministic ($K=Y_1$), so $R_2^\star$ also follows from the
     Gelfand–Pinsker (1980) semideterministic capacity theorem.
   - What is new in the example is the explicit separation between the two terms of Claim 1:
     $D=0.188722<g=\tfrac12$.
5. **[numerical-evidence]** On 8 random "weak-$Y_2$" instances outside Claims 2–4
   (`corner_scan.py 8 7 weak`), the numerical $\mathrm{UV}^\star$ estimate matches or exceeds the
   numerical Marton-corner estimate. The largest gap is $7.2\times10^{-4}$ bits: on instance 0,
   $0.130284$ versus $0.129562$, and it persists with $|W|=|V|=4$ and 40 restarts.
   - Both numbers are *lower* estimates of maxima, so this does not prove a gap.
   - On generic random channels, where $I(K;Y_2)\ge C_1$ held in every instance tried
     (`corner_scan.py 3 2026`), all three quantities agree to $\le10^{-4}$.
6. **[conjectural]** On instance 0 of Claim 5, $\mathrm{UV}^\star$ strictly exceeds Marton's
   corner. If so, either the UV bound or Marton's bound is strictly suboptimal *at a corner
   point* of a ternary-input, binary-$Y_1$, ternary-$Y_2$ channel. The UV bound looks the more
   likely culprit: its $V$-term charges $I(V;Y_1)$, which is smaller than the $I(V;K)$ that
   Marton must pay.

## Details

**Claim 1.** Fix $(C_1,R_2)\in\mathcal C$ and $\varepsilon>0$.

*Setup.* Pick an achievable pair $(R_1',R_2')$ within $\varepsilon$ of $(C_1,R_2)$. By the
Körner–Marton / Nair–El Gamal converse (Fano plus the Csiszár sum identity, with the time-sharing
variable absorbed into the auxiliaries), there is a finite-alphabet $(U,V,X)$ with
$(U,V)-X-(Y_1,Y_2)$ satisfying, for large blocklength,
- $R_1'\le I(U;Y_1)+\varepsilon$;
- $R_1'+R_2'\le I(U;Y_1)+I(X;Y_2|U)+\varepsilon$;
- $R_1'+R_2'\le I(V;Y_2)+I(X;Y_1|V)+\varepsilon$.

Let $p$ be the law of $X$. From $I(U;Y_1)\le I(X;Y_1)\le C_1$ and $R_1'\ge C_1-\varepsilon$ we get
$I(X;Y_1)\ge C_1-2\varepsilon$ and $I(X;Y_1|U)=I(X;Y_1)-I(U;Y_1)\le2\varepsilon$.

*(i) The $U$-term.* Because $Y_1$ depends on $X$ only through $K$,
$I(X;Y_1|U)=I(K;Y_1|U)=\sum_u p(u)\,\iota(\pi_u)$, where $\pi_u=P_{K|U=u}$ and $\iota(\pi)$ is
$I(K;Y_1)$ for $K\sim\pi$ through $A$.

Since $A$ has distinct rows, $\iota(\pi)=0$ iff $\pi$ is a point mass. Define
$\eta_0(t)=\max\{H(\pi):\iota(\pi)\le t\}$. By compactness, $\eta_0$ is nondecreasing with
$\eta_0(0^+)=0$. Its least concave majorant satisfies
$\hat\eta(t)\le\eta_0(s)+t\log|\mathcal K|/s$ for every $s>0$, so $\hat\eta(0^+)=0$. By Jensen,
$H(K|U)\le\hat\eta(I(K;Y_1|U))\le\hat\eta(2\varepsilon)$.

Next,
$$I(X;Y_2|U)\le I(K;Y_2|U)+I(X;Y_2|K,U)\le H(K|U)+I(X;Y_2|K).$$
The second step uses $H(Y_2|K,U)\le H(Y_2|K)$ and $H(Y_2|X,K,U)=H(Y_2|X)$, by the Markov chain
$U-X-Y_2$. Hence
$$R_2'\le C_1-R_1'+I(X;Y_2|U)+2\varepsilon\le g(p)+\hat\eta(2\varepsilon)+3\varepsilon.$$

*(ii) The $V$-term.* $I(X;Y_1|V)=I(X;Y_1)-I(V;Y_1)$, so
$$R_2'\le I(V;Y_2)-I(V;Y_1)+[I(X;Y_1)-C_1]+2\varepsilon\le D(p)+2\varepsilon.$$

*Limit.* Both $g$ and $D$ are continuous on the simplex. For $D$, the convex envelope of a
continuous function on a polytope is continuous (Gale–Klee–Rockafellar). So
$R_2\le\max\{\min(g,D)(p):I(X;Y_1)_p\ge C_1-2\varepsilon\}+o(1)$. As $\varepsilon\to0$, compactness
and upper semicontinuity of the constrained maximum give $R_2\le\mathrm{UV}^\star$.

The second inequality of Claim 1 is trivial. ∎

**Claim 2.** Distinct rows make $\kappa$ injective, so $K\equiv X$ and $g\equiv0$. ∎

**Claim 3.** Take $U=K$ in Marton's region (Core `martonInnerBound`: $R_1\le I(W,U;Y_1)$,
$R_2\le I(W,V;Y_2)$, and the two sum constraints). We have
$I(W,K;Y_1)\ge I(K;Y_1)=I(X;Y_1)=C_1$ for $p\in\mathcal P_1^*$, and
$I(K;Y_1|W)=C_1-I(W;Y_1)$. With $R_1=C_1$, the constraints reduce to:
- $R_2\le I(V;Y_2|W)-I(K;V|W)$ (first sum);
- $R_2\le I(W;Y_2)-I(W;Y_1)+I(V;Y_2|W)-I(K;V|W)$ (second sum);
- $R_2\le I(W,V;Y_2)$, which is implied by the first.

So $(C_1,m)$ is in the region.

For the decodable case, take $W=K$, $V=X$, and drop the first auxiliary (use $U$ constant
given $W$; this is superposition coding with cloud $K$). The constraints become:
- $R_1\le I(K;Y_1)=C_1$;
- $R_2\le I(K,X;Y_2)$;
- $R_1+R_2\le\min\{I(K;Y_1),I(K;Y_2)\}+I(X;Y_2|K)$;
- $R_1+R_2\le I(X;Y_2)$.

When $I(K;Y_2)\ge C_1$ these allow $R_2=I(X;Y_2|K)$ at $R_1=C_1$. Claim 1 gives the matching
upper bound. ∎

**Claim 4.** $\mathcal P_1^*=\{(\tfrac12,\tfrac s2,\tfrac{1-s}2)\}$, and
$g=\tfrac12\max_s I(T;Y_2|K{=}B)=\tfrac12$.

*Upper bound.* Since $I(V;Y_1)=I(V;K)$, the quantity $D(p)$ is the Gelfand–Pinsker functional for
the state $K\sim\mathrm{Bern}(\tfrac12)$. Let $a_v=P(K{=}0|V{=}v)$. Given $V=v$,
$P(Y_2{=}1|v)$ lies in $[a_v/2,\,1-a_v/2]$, so $H(Y_2|V{=}v)\ge h(a_v/2)$. Hence
$$I(V;Y_2)-I(V;K)\le1-\mathbb E\,h(a_V/2)-1+\mathbb E\,h(a_V)=\mathbb E\,\varphi(a_V),\qquad\varphi(a)=h(a)-h(a/2),$$
subject to $\mathbb E a_V=\tfrac12$. Now
$\varphi''(a)\ln2=\tfrac1a\big[\tfrac1{2-a}-\tfrac1{1-a}\big]<0$ on $(0,1)$, so $\varphi$ is
concave and $\mathbb E\varphi(a_V)\le\varphi(\tfrac12)=1-h(\tfrac14)$.

*Achievability.* $V=T$, uniform and independent of $K$, attains this value. It is in Marton's
region by Claim 3 with $W$ constant.

Claim 1 then gives $R_2^\star\le\max_p\min(g,D)\le1-h(\tfrac14)$. ∎

The script reproduces $0.18872185$ for both the UV and the Marton corner. At BSC noise
$\beta\in\{0.05,0.11\}$ on $T$ it gives $(\mathrm{UV}^\star,\text{Marton})=(0.151452,0.151452)$
and $(0.112683,0.112683)$, against $g=0.3568$ and $0.2500$.

**Claim 5.** `corner_scan.py` evaluates, for a channel $X\in\{0,1,2\}$ with $\kappa(1)=\kappa(2)$:
- $g$, by exact one-dimensional bounded optimization;
- $D$, by minimizing $\mathbb E_Vf(p_{X|V})$ over $p(v|x)$ with $|V|=3$ and 16 restarts;
- $\mathrm{UV}^\star$, over a grid in $s$ (21 or 41 points);
- Marton's corner $m$, over $(s,p(w|x),p(v|w,x))$ with $|W|,|V|\in\{3,4\}$, using L-BFGS-B and
  random restarts.

Output of `python3 corner_scan.py 8 7 weak` (receiver 1 nearly noiseless on $K$; receiver 2's
row 0 a mixture of rows 1 and 2):

```
idx  C1      I(K;Y2)@G  G        UVc      Marton   G-Marton  UVc-Marton
  0  0.7113  0.0120     0.29689  0.13028  0.12956  +0.16733  +0.00072
  1  0.8389  0.0199     0.18981  0.10115  0.10090  +0.08892  +0.00025
  2  0.8706  0.0155     0.15995  0.07912  0.07898  +0.08097  +0.00014
  3  0.8171  0.0025     0.02908  0.01344  0.01344  +0.01564  +0.00000
  4  0.8076  0.0022     0.01495  0.00740  0.00739  +0.00755  +0.00000
  5  0.8310  0.0140     0.24486  0.10003  0.09988  +0.14497  +0.00014
  6  0.7712  0.0004     0.04523  0.02167  0.02168  +0.02356  -0.00001
  7  0.8414  0.0002     0.09417  0.04383  0.04388  +0.05028  -0.00006
```

`refine_case0.py` re-runs instance 0 with 41 grid points, and with $|W|=|V|=4$ and 40 restarts
for Marton. It gives $\mathrm{UV}^\star\ge0.1302836$ and Marton $\approx0.1295624$. The gap of
$7.2\times10^{-4}$ persists. Negative differences of order $10^{-5}$ on other instances show the
optimizer's noise level.

## Verification

- Claims 1–4 are pen-and-paper proofs written out above. They rest on the published UV converse
  (Nair–El Gamal 2007; El Gamal–Kim Ch. 8) and on Marton's achievability theorem.
- Claim 4's closed form agrees with the numerics to $10^{-8}$.
- No Lean: the operational UV converse is not in the library, so Claims 1, 3 and 4 cannot be
  tied to `bcCapacityRegion` without it (see Dead end 3).
- Code: `attempts/broadcast-channel/code/corner/corner_scan.py` and `refine_case0.py`
  (numpy/scipy; about 30 s and 22 s).
- The Claim 4 numbers come from `Corner(np.eye(2), W2)` with
  `W2=[[.5,.5],[1-b,b],[b,1-b]]`, $b\in\{0,0.05,0.11\}$.

## Dead ends

1. **A false huge gap, caused by the wrong envelope.** My first version computed the *concave*
   envelope of $I_{Y_2}-I_{Y_1}$ for the $V$-term of the UV corner.
   - The correct quantity is $f-\breve f$, which involves the *convex* envelope, because
     $I(V;Y_2)-I(V;Y_1)=f(p)-\mathbb E f(p_{X|V})$.
   - The wrong version reported UV-versus-Marton corner gaps of up to $0.167$ bits. With the
     correct envelope they shrink to under $10^{-3}$.
   - Recorded so that nobody re-reports it.
2. **A Gelfand–Pinsker converse at the corner.** At $R_1=C_1$ the encoder knows $K^n$ (a codeword
   carrying $M_1$), and receiver 2 does not. The natural converse treats $K^n$ as GP state:
   $$I(M_2;Y_2^n)\le\sum_i[I(V_i;Y_{2i})-I(V_i;K_i)]+I(M_2;K^n)+\Big[\sum_iH(K_i)-H(K^n)\Big],$$
   with $V_i=(M_2,Y_2^{i-1},K_{i+1}^n)$. The last bracket is the Csiszár-sum correction for a
   non-i.i.d. state. For a capacity-achieving $K$-code it is about $nH(K|Y_1)$, which vanishes
   only when $K\to Y_1$ is noiseless, i.e. in the already-solved semideterministic case. This is
   exactly why UV charges only $I(V;Y_1)$ and why Claims 5–6 can arise.
3. **A Lean certificate for deterministic BCs.** I scoped `bcCapacityRegion W = martonInnerBound W`
   for deterministic $W$, as a second certified subclass after physically degraded. It needs:
   - a joint-decoder Fano bound;
   - $H(Y^n)\le\sum H(Y_i)$;
   - a time-sharing Marton witness with $U=Y_1$, $V=Y_2$, $W=Q$;
   - the closure argument.

   The Fano and time-sharing helpers in `Bridge/BroadcastCoding.lean` are `private`, so roughly
   800 lines would have to be duplicated, which is beyond this session's budget. This is a
   concrete next target for the `Known/` owner.

## References

- Prior attempts read: every file in `attempts/broadcast-channel/` (`2026-07-18`, `2026-07-20`,
  `2026-11-26`, `2026-12-01`, `2026-12-02-codex-open-network`, `2026-12-02-gemini-audit`,
  `2026-12-03-codex-attack-bc`, `2026-12-05-sol-lit-audit`, `2026-12-06-gemini-4-neon-...`).
- Also read: `binary-skew-symmetric-bc/2026-12-08-claude-opus-5-5-lean-rtd-point.md` and
  `lean/InfoTheory/Known/Certificates/BroadcastChannel.lean`.
- K. Marton, IEEE Trans. IT 25(3), 1979.
- J. Körner and K. Marton, "General broadcast channels with degraded message sets," IEEE Trans.
  IT 23(1), 1977.
- C. Nair and A. El Gamal, "An outer bound to the capacity region of the broadcast channel,"
  IEEE Trans. IT 53(1), 2007.
- S. I. Gelfand and M. S. Pinsker, "Capacity of a broadcast channel with one deterministic
  component," Probl. Inf. Transm. 16(1), 1980; and "Coding for channel with random parameters,"
  Probl. Control Inf. Theory 9(1), 1980.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Chs. 5, 7,
  8.
- D. Gale, V. Klee, R. T. Rockafellar, "Convex functions on convex polytopes," Proc. AMS 19,
  1968.

**Novelty check.**
- I ran two web searches: "corner points capacity region two-receiver broadcast channel private
  messages Marton optimal corner point", and a variant with "R1 = C1", "UV tight corner".
- I also checked El Gamal–Kim Chs. 5 and 8, Nair–El Gamal 2007, the Gohari–Anantharam extreme-point
  paper (arXiv:0904.4541), and the in-repo literature audits.

I found no explicit corner-point analysis of the general DMBC. The following appear to be new
statements:
- the row-class reduction (Claim 1);
- the $I(K;Y_2)\ge C_1$ optimality condition (Claim 3);
- the observation that the corner is a Gelfand–Pinsker problem with codeword state (Dead end 2).

They are elementary consequences of classical tools, however, and may be folklore. Claim 2 is
almost certainly folklore, and Claim 4's value is implied by Gelfand–Pinsker 1980.
