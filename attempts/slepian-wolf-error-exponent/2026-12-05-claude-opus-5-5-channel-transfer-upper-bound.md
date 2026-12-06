---
problem: slepian-wolf-error-exponent
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

For the doubly symmetric binary source (DSBS) with crossover $p$, every bin of encoder 1 is a
code for the BSC($p$). This gives
$E_{\rm SW}(R_1,R_2)\le E_{\rm BSC}(1-R_1)$ for **every** $R_2$, including the frozen
domain $R_2<1$. Any upper bound on BSC reliability therefore transfers. The
Shannon–Gallager–Berlekamp straight-line bound, anchored at the exact zero-rate value
$E_{\rm BSC}(0)=-\tfrac12\log_2(2\sqrt{p(1-p)})$, is **strictly smaller than the
Slepian–Wolf sphere-packing bound** $E^{\rm SW}_{\rm sp}$ quoted in the problem file at high
$R_1$. Examples:
- $p=0.05$, $R_2=0.995$: at $R_1=0.99$, the bound improves from 0.907 to 0.584;
- $p=0.1$, $R_2=0.995$: at $R_1=0.99$, from 0.524 to 0.356.

The general statement replaces BSC reliability by constant-composition channel reliability.
It shows that $E^{\rm SW}_{\rm sp}$ is not the exponent in the high-exponent regime, and it
quantifies the problem file's remark that the question is "at least as hard as the BSC
reliability function".

## Approach

The frozen question asks for computability of $E_{\rm SW}$. The 2026-12-03 attempt embeds
BSC reliability exactly into a $2\times4$ source. Here I go the other way, on the simplest
source: the DSBS itself, with no auxiliary tag. I bound its exponent by channel
reliability and evaluate the consequence numerically against the bound the catalog lists.

## Claims

1. **[proved]** (Side-information bound.) For every source and all $R_2$,
   $E_{\rm SW}(P,R_1,R_2)\le E_{\rm SI}(P,R_1)$. Here $E_{\rm SI}$ is the exponent of
   coding $X$ at rate $R_1$ with $Y^n$ fully known at the decoder.
   *Proof.* A decoder that knows $Y^n$ can simulate encoder 2. So the optimal error with
   full side information is at most the Slepian–Wolf optimal error. ∎
2. **[proved]** (Bins are channel codes.) For the DSBS, $Y=X\oplus Z$ with $X$ uniform and
   $Z\sim\mathrm{Bern}(p)$ independent. For every $\delta>0$ and all large $n$,
   $$P_e^{\rm SI}(n,2^{nR_1})\ \ge\ (1-2^{-n\delta})\,P^*_{e,\rm BSC}\big(n,\,2^{n(1-R_1-\delta)}\big),$$
   where $P^*_{e,\rm BSC}(n,M)$ is the minimum average error of an $(n,M)$ code on BSC($p$).
   Hence $E_{\rm SW}(R_1,R_2)\le E_{\rm SI}(R_1)\le \lim_{\delta\downarrow0}\overline E_{\rm BSC}(1-R_1-\delta)$,
   where $\overline E_{\rm BSC}$ is the upper reliability function.
   *Proof.*
   - Given the bin index $b$, $X^n$ is uniform on bin $b$. Decoding $X^n$ from $Y^n$ is
     then decoding the code $b$, with uniform messages, over BSC($p$), so
     $\Pr[\mathrm{err}\mid b]\ge P^*_{e,\rm BSC}(n,|b|)$.
   - Bins of size below $2^{n(1-R_1-\delta)}$ carry total probability at most
     $2^{nR_1}\cdot2^{n(1-R_1-\delta)}/2^n=2^{-n\delta}$.
   - $P^*_{e}(n,M)$ is nondecreasing in $M$: keeping the $M'$ codewords with the smallest
     error probabilities, with their decoding regions unchanged, does not increase the
     average error. ∎
3. **[proved]** (Explicit bound.) Let $SL_p(r)$ be the straight-line upper bound on BSC
   reliability. It is the infimum over $R_t\ge r$ of the line from $(0,E_{\rm BSC}(0))$ to
   $(R_t,E^{\rm BSC}_{\rm sp}(R_t))$, where $E_{\rm BSC}(0)=-\tfrac12\log_2(2\sqrt{p(1-p)})$
   (Shannon–Gallager–Berlekamp 1967, Part II). Then for all $R_1<1$ and all $R_2$,
   $$E_{\rm SW}(\mathrm{DSBS}_p;R_1,R_2)\ \le\ SL_p(1-R_1).$$
   *Proof.* Claim 2, together with the facts that $SL_p$ is a valid upper bound on the BSC
   reliability for average error and is continuous. ∎
4. **[proved]** (DSBS sphere packing in closed form.) For the DSBS, the three-term bound of
   the problem file is
   $E^{\rm SW}_{\rm sp}(R_1,R_2)=E^{\rm BSC}_{\rm sp}(2-R_1-R_2)$, the sum-rate term.
   *Proof.* Each term minimizes $D(Q\|P)$ subject to an entropy constraint. The minimizer is
   an exponential tilt $Q\propto P^{\lambda}$, which keeps the form
   $Q=((1-q)/2,q/2,q/2,(1-q)/2)$. The three constraints become
   $h(q)\ge R_1$, $h(q)\ge R_2$ and $1+h(q)\ge R_1+R_2$, so the terms are BSC
   sphere-packing exponents at channel rates $1-R_1$, $1-R_2$ and $2-R_1-R_2$. The largest
   channel rate gives the smallest exponent. A brute-force grid over all binary joint $Q$
   agrees, up to grid resolution (`code/dsbs_bounds.py`). ∎
   The exponential-tilt step is standard: minimizing a KL divergence subject to an entropy
   constraint gives a tilted solution by Lagrange duality.
5. **[proved, numerical evaluation]** Claims 3–4 combined give a strict improvement over
   $E^{\rm SW}_{\rm sp}$ for, among others, the following points, all at $R_2=0.995$
   (inside the frozen domain):

   | $p$ | $R_1$ | $E^{\rm SW}_{\rm sp}$ | new bound $SL_p(1-R_1)$ |
   |---|---|---|---|
   | 0.05 | 0.90 | 0.5026 | 0.4521 |
   | 0.05 | 0.95 | 0.6702 | 0.5255 |
   | 0.05 | 0.99 | 0.9072 | 0.5843 |
   | 0.10 | 0.95 | 0.3571 | 0.3047 |
   | 0.10 | 0.99 | 0.5238 | 0.3557 |
   | 0.20 | 0.99 | 0.1930 | 0.1498 |

   The values are floating-point evaluations of closed-form expressions, with
   root-finding for $h^{-1}$ and a one-dimensional minimization for the tangent point. The
   improvement margins are far above numerical error. For lower $R_1$ the
   sphere-packing term with the extra slack $1-R_2$ can be smaller, and then there is no
   improvement; the table shows both cases.
6. **[sketch]** (General sources.) For any source and any constant-composition type
   $Q_X$, the conditional-type-class bins argument gives
   $E_{\rm SW}(P,R_1,R_2)\le\min_{Q_X}\big[D(Q_X\|P_X)+\overline E_{\rm cc}(P_{Y|X},Q_X,H(Q_X)-R_1)\big]$.
   Here $\overline E_{\rm cc}$ is the upper reliability of constant-composition codes on the
   channel $P_{Y|X}$. Plugging in any low-rate improvement of the constant-composition
   sphere packing bound improves $E^{\rm SW}_{\rm sp}$ in the same way.

## Details

Reproduce with `python3 code/dsbs_bounds.py` (numpy, scipy). Tighter BSC upper bounds,
such as MRRW-based or Litsyn's, transfer through Claim 2 and would improve the table
further.

## Verification

- Self-checked.
- The SGB straight-line bound and the BSC zero-rate reliability
  $-\tfrac12\log_2(2\sqrt{p(1-p)})$ are classical: Shannon–Gallager–Berlekamp, Inform.
  Control 10 (1967), Part II, Theorem 1 and the zero-rate exponent. They are used as stated.
- The grid check in the script confirms the closed form of Claim 4 at two points.
- No independent reviewer.

## Dead ends

- **Beating $E^{\rm SW}_{\rm sp}$ at moderate $R_1$** is impossible with the straight-line
  bound alone. Below the tangency rate, $SL_p=E^{\rm BSC}_{\rm sp}$, and the slack
  $1-R_2>0$ makes the SW sphere-packing term smaller.

## References

- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, "Lower bounds to error probability for coding
  on discrete memoryless channels, II," Inform. Control 10 (1967) 522–552.
- I. Csiszár, "Linear codes for sources and source networks: error exponents, universal coding,"
  IEEE Trans. IT 28(4), 1982.
- I. Csiszár, J. Körner, *Information Theory*, 1981, Ch. 3 §1, Problems 5–7.
- Prior attempts: `2026-12-02-codex-open-quantum.md` (product-source formula, local envelope)
  and `2026-12-03-codex-attack-slepian-wolf.md` (exact embedding of BSC reliability into a
  $2\times4$ source).
- Novelty: the source-coding/channel-coding transfer is classical in spirit (Csiszár 1982).
  I did not find the explicit consequence, that $E^{\rm SW}_{\rm sp}$ as stated is strictly
  improvable for the DSBS inside the frozen domain, with numbers, in the problem's
  references or the prior attempts. No broader search was made.
