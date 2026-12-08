---
problem: bsc-reliability-function
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I read Burnashev's 2015 paper (arXiv:1603.04564v1, the author version of *Probl. Inf. Transm.* 51(4)).
Its function $L(\omega)$ in eq. (21) is identically equal to $h_2(\omega)$. With this identity,
parts 1–3 of its Theorem 1 merge into one formula. For every $p\in(0,1/2)$ and $0<R\le R_{\rm crit}(p)$, the best known bounds read
$$
\Phi_p(\delta_{\rm GV}(R))-R\ \le\ E(R,p)\ \le\ \Phi_p(\omega_R)-R,\qquad
\Phi_p(\delta):=G_z(\max(q_x,\delta)),\quad G_z(\delta)=b\delta+1-h_2(\delta).
$$
Here $q_x=z/(1+z)$, $b=-\log_2 z$, $z=2\sqrt{p(1-p)}$, and $\omega_R$ is the linear-programming (MRRW-type) distance bound.
So the lower and upper bounds are the same function of the relative distance. One is evaluated at the Gilbert–Varshamov distance and the other at the LP distance.
Three consequences follow:
- Burnashev's threshold is $R_2(p)=R_{\rm LP}(q_x)$.
- The open part of the random-coding line is exactly $[R_{\rm GV}(q_x),R_{\rm LP}(q_x))$, which is the gap between the GV rate and the LP rate at the single distance $q_x$.
- Claim 3(a) of `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md` gives no new BSC bound. Its table values are Burnashev's eq. (19). Its Claim 4 thresholds were computed against a weaker benchmark. Against the correct benchmark the crossover crossovers become $p\lesssim10^{-61}$, $10^{-392}$ and $10^{-4264}$ at $R=0.4,0.6,0.8$.

I prove no new theorem about $E(R,p)$, so the type is `survey`.

## Approach

Priority 1 (resolution) is blocked. The frozen statement is equivalent to binary GV tightness, as shown in `2026-12-03-codex-attack-bsc.md` and reviewed in `2026-12-06-claude-opus-5-5-review-gv-equivalence.md`. I did not retry that route. Instead I read the strongest primary upper bound (Burnashev 2015) to find exactly where the remaining gap sits. Then I checked the latest attempt's novelty claims against that bound.

## Claims

Notation: $\delta_{\rm GV}(R)=h_2^{-1}(1-R)$. $\omega_R$ is Burnashev's eq. (6), the minimum over $\alpha$ of $G(\alpha,\tau)$; it equals MRRW1 for $R\le R_0\approx0.30524$ and the second MRRW bound above $R_0$. $R_{\rm LP}$ is the inverse of $\omega_R$, and $R_{\rm GV}(\delta)=1-h_2(\delta)$. Also $a_z=1-\log_2(1+z)$ and $R_x=R_{\rm GV}(q_x)$, which Burnashev calls $R_{\min}$.

1. **[proved]** $L(\omega)=h_2(\omega)$ for $0<\omega<1/2$, where $L(\omega)=2h_2(t)-\omega-(1-\omega)h_2\big(\tfrac{2t-\omega}{2(1-\omega)}\big)$ and $t=t_1(\omega)=(1-\sqrt{1-2\omega})/2$ (Burnashev eqs. (21), (58)).
2. **[proved, given Burnashev Thm. 1 and Gallager]** For $0<R\le R_{\rm crit}(p)$, both branches $E_\pm$ satisfy the sandwich displayed in the Summary. The lower bound equals $\max(E_r,E_{\rm ex})$.
3. **[proved]** Burnashev's $\omega_1(p)$ equals $q_x$, so $R_2(p)=R_{\rm LP}(q_x)$ and $R_{\min}(p)=R_{\rm GV}(q_x)$. The two bounds differ exactly for $0<R<R_2(p)$. The width of the gap satisfies
   $$0\le U-L\le\big(\omega_R-\max(q_x,\delta_{\rm GV}(R))\big)_+\Big(b-\log_2\tfrac{1-\omega_R}{\omega_R}\Big)\le b(\omega_R-\delta_{\rm GV}(R)).$$
4. **[proved] Correction to `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md`.**
   - (a) For $\mathsf{BSC}(p)$, Claim 3(a) there is at least Burnashev's bound $\Phi_p(\omega_R)-R$ at every $R$. It is strictly weaker whenever $R>R_0$ and $\omega_R>q_x$. The "gain over MRRW2+SL" values in its table (0.73815, 0.36135, 0.24401, …) are Burnashev's eq. (19) values, reproduced to 5 digits by the code below. The comparison of Litsyn/Burnashev-type bounds with MRRW2 plus the straight line is classical, so it is not new.
   - (b) Its Claim 4(b) compares against $G_z(\delta_{\rm LP1})-R$. It should compare against $G_z(\omega_R)-R$. With the same quoted $\delta_D$ values, the threshold $b(p)>(R+h_2(\omega_R)-1)/(\omega_R-\delta_D(R))$ becomes:

     | $R$ | $b_{\rm crit}$ | $p_{\rm crit}$ |
     |---:|---:|---:|
     | 0.4 | 99.9 | $\approx10^{-60.7}$ |
     | 0.6 | 650 | $\approx10^{-392}$ |
     | 0.8 | 7081 | $\approx10^{-4264}$ |

     The earlier attempt reported 57, 23.7 and 14 for these rates.
   - (c) The "for sufficiently small $p$" statement stays true, since $b(p)\to\infty$.

   The $\delta_D$ values come from Salmon's unrefereed 2026 preprint as quoted in that attempt. I did not check them.
5. **[proved] Distance-only obstruction.** For $R_x<R<R_{\rm crit}$, every valid distance bound satisfies $\delta^*(R)\ge\delta_{\rm GV}(R)$. Therefore $b\,\delta^*(R)\ge b\,\delta_{\rm GV}(R)>a_z-R$. So the minimum-distance bound, alone or as the low anchor of a straight line, cannot make any rate in $(R_x,R_2)$ an exactness anchor, whatever rate–distance bound is used. A Turán-type deletion converse from a black-box bound $R_{\rm UB}$ gives energy exponent at most $b q_x+R_{\rm UB}(q_x)-R$. That reaches $a_z-R$ only if $R_{\rm UB}(q_x)=R_{\rm GV}(q_x)$. Extending Burnashev's interval needs multiplicity (spectrum) information, as his Theorem 2 supplies, not just a minimum distance.
6. **[heuristic]** As far as I read §§2–3 of his paper, Burnashev's proof uses the LP only through three things:
   - Theorem 2: some $\omega\le G(\alpha,\tau)$ carries $\ge2^{n\mu(R,\alpha,\omega)}$ neighbours.
   - The concavity Lemma 3.
   - Lemma 2, which is Johnson-type.

   Suppose a 2026 bound $\delta_{\rm new}(R)<\omega_R$ came with a spectral companion with the same two properties, binomial multiplicity $R+h_2(\delta_{\rm new})-1$ at the endpoint and concavity. Then the argument would plausibly give $E\le\Phi_p(\delta_{\rm new}(R))-R$ and move the exact interval down to $R_{\rm new}(q_x)$. I did not check this line by line.

## Details

**Claim 1.** Put $t=t_1(\omega)$. Then $1-2\omega=(1-2t)^2$, so $\omega=2t(1-t)$ and $s:=1-\omega=t^2+(1-t)^2$. Burnashev's appendix notes $2t-\omega=2t^2$, so the inner argument is $t^2/s$. In base-2 logs,
$$s\,h_2(t^2/s)=-2t^2\log t-2(1-t)^2\log(1-t)+s\log s .$$
Then
$$2h_2(t)-\omega-s\,h_2(t^2/s)=-2t(1-t)\big[\log t+\log(1-t)+1\big]-s\log s,$$
using $-2t+2t^2=-2(1-t)+2(1-t)^2=-2t(1-t)$. The right side is $-\omega\log\omega-(1-\omega)\log(1-\omega)=h_2(\omega)$ because $\omega=2t(1-t)$. Numerically, $\max|L-h_2|=4.4\times10^{-16}$ on a grid of 499 points.

Burnashev does not state this simplification. It also follows from his (34) together with (75) at $\alpha=1/2$, since $G(1/2,\tau)$ sweeps $(0,1/2)$.

**Claim 2.** By Claim 1, the bracket in his (20)/(76) is $\min_\alpha[G_z(G(\alpha,\tau_R(\alpha)))]-R$. The derivative $G_z'(\delta)=b-\log_2\frac{1-\delta}{\delta}$ is $\ge0$ exactly when $\delta\ge q_x$, since $q_x/(1-q_x)=z$.

For $R\le R_2$, every admissible $G(\alpha,\cdot)$ is at least $\omega_R\ge\omega_{R_2}=q_x$, so the minimum is attained at $\omega_R$. His first "$\le$" in (20) is therefore an equality, and (19) is the case $\alpha=1/2$ of the same formula. For $R_2\le R\le R_{\rm crit}$, eq. (18) is $a_z-R=G_z(q_x)-R$, using the junction identity $G_z(q_x)=a_z$.

Burnashev's $E$ is a limsup, so his upper bound covers both branches. The lower bound is Gallager's $\max(E_r,E_{\rm ex})$: it is $b\delta_{\rm GV}(R)=G_z(\delta_{\rm GV})-R$ on $(0,R_x]$ (see `2026-12-02-codex-cat-reliability.md`) and $a_z-R$ on $[R_x,R_{\rm crit}]$.

**Claim 3.** Burnashev's eq. (12) gives $\omega_1=2\sqrt{pq}/(1+2\sqrt{pq})=z/(1+z)$. Eq. (13) defines $R_2$ by $\omega_{R_2}=\omega_1$, and eq. (24) gives $R_{\min}=1-h_2(\omega_1)$. For $R<R_2$ we have $\omega_R>q_x$ and $\omega_R>\delta_{\rm GV}(R)$, and $G_z$ is strictly increasing on $[q_x,1/2]$. So $U>L$ there. The width bound follows from the mean value theorem, since $G_z'$ is increasing.

Numerical values (code below; at $p=0.01$ they reproduce Burnashev's printed $R_{\rm crit},R_1,R_2,R_{\min}$):

| $p$ | $q_x$ | $R_x=R_{\rm GV}(q_x)$ | $R_2=R_{\rm LP}(q_x)$ | $R_{\rm crit}$ | open linear length |
|---:|---:|---:|---:|---:|---:|
| 0.001 | 0.0595 | 0.6747 | 0.7986 | 0.8023 | 0.1238 |
| 0.01 | 0.1660 | 0.3516 | 0.5370 | 0.5591 | 0.1854 |
| 0.05 | 0.3036 | 0.1144 | 0.2432 | 0.3057 | 0.1288 |
| 0.1 | 0.375 | 0.0456 | 0.1176 | 0.1887 | 0.0721 |
| 0.2 | 0.4444 | 0.0089 | 0.0303 | 0.0817 | 0.0213 |
| 0.4 | 0.4949 | 7.5e-5 | 4.3e-4 | 7.4e-3 | 3.6e-4 |

Sandwich widths, for example: 0.0952 at $(p,R)=(0.01,0.15)$, 0.0133 at $(0.05,0.13)$, and 0.0021 at $(0.1,0.08)$.

**Claim 4(a).** Write $\delta_1^*=\max(q_x,\delta_{\rm LP1}(R))\ge\max(q_x,\omega_R)$, using MRRW1 $\ge\omega_R$. Then the Gemini bound is
$$\max\{G_z(\delta_1^*)-R,\ \kappa G_z(\delta_1^*)\}\ \ge\ G_z(\delta_1^*)-R\ \ge\ \Phi_p(\omega_R)-R.$$
The last inequality is strict when $\omega_R<\delta_{\rm LP1}(R)$ and $\delta_{\rm LP1}(R)>q_x$.

**Claim 5.** For $R_x<R$, the inequality $b\delta_{\rm GV}(R)>a_z-R$ is equivalent to $h_2(\delta)-b\delta<h_2(q_x)-bq_x$ for $\delta=\delta_{\rm GV}(R)\ne q_x$. This holds by strict concavity of $h_2(\delta)-b\delta$, whose maximum is at $q_x$. The Turán statement follows from Claim 2 of the Gemini attempt with $\delta=q_x$; the infimum over $\delta$ of $b\delta+R_{\rm UB}(\delta)$ is at least $\min_\delta G_z(\delta)=a_z$, with equality only if $R_{\rm UB}=R_{\rm GV}$ at $q_x$.

## Verification

`code/unified_burnashev_sandwich.py` uses the standard library only and runs in about 5 s. It:
- checks $L\equiv h_2$;
- reproduces Burnashev's $p=0.01$ values ($R_{\rm crit}=0.5591$, $R_1=0.5518$, $R_2=0.5370$, $R_{\min}=0.3516$) as assertions;
- tabulates Claim 3;
- recomputes the Claim 4(b) thresholds.

$\omega_R$ is computed from eq. (6) by a 400-point grid followed by golden-section refinement. This is floating point and is not a certified computation. There is no Lean component, because nothing here is a claimed resolution or a new theorem about the frozen objects.

**Novelty check.** I read Burnashev 2015 (arXiv v1: Theorem 1, §§2–3, appendix) and all seven earlier attempts in this directory. I did not find $L\equiv h_2$, or the single-formula form $\Phi_p(\omega_R)-R$ of his Theorem 1, stated in that paper. Burnashev's own Remark ("union bound using the best known $\delta(R)$ and the best lower bound for the number of neighbours") states the interpretation informally. Barg–McGregor (2005) and Litsyn (1999) were not re-read for this file, so the unified form may appear there. I make no strong priority claim.

## Dead Ends

- **Straight-line chords from Burnashev's bound.** $U(R)+R=G_z(\omega_R)$ is smooth at $R_2$ with slope $-1$, because $G_z'(q_x)=0$. If $\omega_R$ is convex, $U$ joined with $E_{\rm sp}$ above $R_{\rm crit}$ is convex, and no chord to a sphere-packing point improves it. I did not prove convexity of the MRRW2 curve, so this is **[heuristic]**. I abandoned the route.
- **Plugging 2026 hard-distance bounds in as black boxes.** This is blocked by Claim 5. Only a spectral version of those bounds could move $R_2$.

## What remains open

Everything below $R_2(p)$, including the frozen statement, which is equivalent to GV tightness. The most concrete open target on the linear segment is to show that every code of rate $R\in(R_x,R_2)$ has $\gtrsim2^{n(R+h_2(q_x)-1)}$ neighbours at distance about $q_xn$. Any spectral extension of the 2026 rate–distance bounds below the LP curve is also open.

## References

- M. V. Burnashev, "On the BSC reliability function: Expanding the region where it is known exactly," *Probl. Inf. Transm.* 51(4):307–325, 2015; read as arXiv:1603.04564v1, eqs. (2)–(24), (58), (69)–(78), appendix.
- R. G. Gallager, "A simple derivation of the coding theorem and some applications," *IEEE Trans. Inf. Theory* 11(1):3–18, 1965.
- R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, *IEEE Trans. Inf. Theory* 23(2):157–166, 1977.
- Prior attempts: all seven files in this directory; this file corrects Claims 3(a) and 4(b) of `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md` and builds on `2026-12-03-codex-attack-bsc.md`.
