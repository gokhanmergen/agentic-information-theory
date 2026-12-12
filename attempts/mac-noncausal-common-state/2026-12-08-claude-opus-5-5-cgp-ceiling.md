---
problem: mac-noncausal-common-state
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The fair binary switch window is $\log_2\varphi=0.694242\le C_{\rm sum}\le0.847702$. Its lower
end comes from one common-auxiliary Gel'fand–Pinsker (CGP) scheme
(`2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md`, Claim 4). I ask whether some
other CGP scheme can raise the lower end.

- **Proved:** every CGP sum rate, with any finite auxiliaries and any time sharing, is at most
  $\Phi^\ast$. This is the supremum of an explicit five-parameter function $\Phi$ for a single
  binary "slice" (Claim 1).
- **Numerical evidence:** $\Phi^\ast=\log_2\varphi$ (Claim 2). If so, the golden-ratio rate is
  exactly the CGP sum capacity of the fair binary switch.
- **Numerical evidence:** CGP run on two-letter super-symbols stays at $\log_2\varphi$ in
  randomized and warm-started searches (Claim 3).

So any improvement of the $0.694$ lower bound probably needs a scheme outside CGP. The new upper
bound applies to CGP only. It does not touch the operational upper bound $0.8477$ or the
computability question.

## Approach

For the CGP sum rate I average its two sum-rate constraints with equal weights, instead of
taking their minimum. Several things then happen:

- the $I(U_0;Y)-I(U_0;S)$ term mostly cancels;
- the leftover $H(Y)-H(S)$ is $\le0$ on the fair binary switch;
- the rest is an average over $U_0$ of a function of a single slice. In each slice, the
  auxiliaries reduce to the binary "would-be inputs" $V_1,V_2$.

The weight $\theta=1/2$ is not arbitrary. Numerically, $\min_\theta\sup(g+\theta d)$ is
attained at $\theta=1/2$ (Claim 2).

## Claims

Setup and notation:

- **Channel.** $Y=X_1$ if $S=0$ and $Y=X_2$ if $S=1$. Everything is binary, and
  $S\sim{\rm Bern}(1/2)$ is known noncausally to both encoders.
- **The CGP region** is the one of the gemini attempt, Claim 4 / Step 4. Its law is
  $p(s)p(u_0|s)p(u_1,x_1|u_0,s)p(u_2,x_2|u_0,s)$, and its constraints are:
  - (A1) $R_1\le I(U_1;Y|U_0U_2)-I(U_1;S|U_0)$;
  - (A2) the same with the indices swapped;
  - (A3) $R_1+R_2\le I(U_1U_2;Y|U_0)-I(U_1;S|U_0)-I(U_2;S|U_0)$;
  - (A4) $R_1+R_2\le I(U_0U_1U_2;Y)-I(U_0;S)-I(U_1;S|U_0)-I(U_2;S|U_0)$.

  The region also allows a time-sharing variable $Q$, and $R_{\rm CGP}$ is its maximal sum rate.
- **Slice quantities.** Take $S\sim{\rm Bern}(\sigma)$ and binary $V_1,V_2$ with $V_1-S-V_2$,
  and let $Y=V_1$ if $S=0$ and $Y=V_2$ if $S=1$. Define
  $$\Phi=H(S|V_1V_2Y)-I(V_1;V_2)+\tfrac12\big(H(Y)-H(S)\big),\qquad
  \Phi^\ast=\sup_{\sigma,P_{V_1|S},P_{V_2|S}}\Phi .$$
  The supremum runs over five real parameters.

1. **[proved]** $R_{\rm CGP}\le\Phi^\ast$ on the fair binary switch. Moreover
   $\Phi^\ast\ge\log_2\varphi$, because the golden-ratio slice attains it, so
   $\log_2\varphi\le R_{\rm CGP}\le\Phi^\ast$.
2. **[numerical]** $\Phi^\ast=\log_2\varphi$ to within the search accuracy.
   - *Update 2026-12-11:* now proved exactly, with a Lean-checked slice inequality, in
     `2026-12-11-claude-opus-5-5-cgp-golden-ceiling-proof.md`.
   - Nelder–Mead with 400 random starts gives $0.69424191363062$. This equals
     $\log_2\varphi=0.69424191363062$ to $10^{-15}$.
   - The run dropped the $-I(V_1;V_2)$ term, so it searched an upper relaxation of $\Phi$.
   - The maximizer is the golden slice: $\sigma=(5+\sqrt5)/10$, $V_1\equiv1$, and
     $P(V_2=1|S=1)=1/\varphi$.
   - A $121^3\times31^2$ grid over the relaxation gives $0.6942385<\log_2\varphi$.
   - The scan of $F(\theta)=\sup(g+\theta d)$ gives $F(1/2)=\log_2\varphi$ and
     $F(1/4)=F(3/4)=0.7727$, so $\theta=1/2$ is the best weight.
   - None of this is an interval-arithmetic certificate.
   - **[conjectural]** consequence: $R_{\rm CGP}=\log_2\varphi$ exactly for the fair binary
     switch.
3. **[numerical]** CGP searches stay at $\log_2\varphi$:
   - SLSQP over the single-letter CGP region with $|\mathcal U_0|=2,3$ and $U_i=X_i$ gives
     $0.6942419$.
   - The same search on the two-letter product channel ($4$ states, $|\mathcal U_0|=4$, block
     inputs) was warm-started at the product of two golden schemes and perturbed by logit noise
     $\sigma=0.3$ (3 seeds). It returns to $0.6942417$–$0.6942419$ per use, so no ascent
     direction was found.
   - A cold random start at $k=2$ reached only $0.5633$, so the cold search is unreliable.

## Details

### Proof of Claim 1

1. **Deterministic encoders suffice.** Write $X_i=f_i(U_0,U_i,S,W_i)$ (functional
   representation), with $W_1,W_2$ independent of each other and of everything else. Replace
   $U_i$ by $U_i'=(U_i,W_i)$.
   - $I(U_i';S|U_0)=I(U_i;S|U_0)$, because $W_i$ is independent of $(U_0,U_i,S)$.
   - $I(U_1'U_2';Y|U_0)\ge I(U_1U_2;Y|U_0)$, and likewise for $I(U_0U_1'U_2';Y)$.
   - The product form of the CGP law is preserved.

   So (A3) and (A4) do not decrease, and only (A3) and (A4) are used below. From now on
   $X_i=f_i(U_0,U_i,S)$. Set $V_1=f_1(U_0,U_1,0)$ and $V_2=f_2(U_0,U_2,1)$, the input each
   sender would send if active. Then $Y$ is a deterministic function of
   $(U_0,U_1,U_2,S)$. Also $V_1-(S,U_0)-V_2$, since $U_1-(S,U_0)-U_2$.

2. **Slice identity.** Since $H(Y|U_0U_1U_2S)=0$, the chain rule gives
   $$\text{(A3)}=\mathbb E_{U_0}\big[H(Y|u_0)-H(S|u_0)+H(S|U_1U_2Y,u_0)-I(U_1;U_2|u_0)\big].$$
   This is the identity of the gemini attempt (Claim 4, Step 1), applied conditionally on
   $u_0$. Given $u_0$, $V_i$ is a function of $U_i$. Two monotonicity steps follow:
   - $H(S|U_1U_2Y,u_0)\le H(S|V_1V_2Y,u_0)$, because conditioning reduces entropy;
   - $I(U_1;U_2|u_0)\ge I(V_1;V_2|u_0)$, by data processing.

   Write $g(u_0)=H(S|V_1V_2Y,u_0)-I(V_1;V_2|u_0)$ and $d(u_0)=H(Y|u_0)-H(S|u_0)$. Then
   $\text{(A3)}\le\mathbb E[g+d]$.

3. **Averaging.** We have $\text{(A4)}=\text{(A3)}+I(U_0;Y)-I(U_0;S)$, and
   $I(U_0;Y)-I(U_0;S)=H(Y)-H(S)-\mathbb E[d]$. Hence
   $$R_1+R_2\le\min(\text{A3},\text{A4})\le\tfrac12(\text{A3}+\text{A4})
   \le\mathbb E_{U_0}\big[g+\tfrac12 d\big]+\tfrac12\big(H(Y)-H(S)\big).$$
   - $H(S)=1\ge H(Y)$, because $Y$ is binary and $S$ is fair. So the last term is $\le0$.
   - Each slice $u_0$ is an instance of the slice problem with $\sigma=P(S=1|u_0)$, so
     $g(u_0)+\tfrac12d(u_0)=\Phi\le\Phi^\ast$.

   Therefore $R_1+R_2\le\Phi^\ast$.

4. **Time sharing.** With a time-sharing variable $Q$, apply step 3 for each $q$. The bound
   $H(Y|q)\le1=H(S|q)$ still holds, because $S$ is independent of $Q$.

5. **The golden slice attains $\log_2\varphi$.** Take $\sigma=1-q^\ast$ with
   $q^\ast=(5-\sqrt5)/10$, $V_1\equiv1$, $V_2=1$ at $S=0$, and $P(V_2=1|S=1)=1/\varphi$.
   - $P(Y=0)=\sigma(1-1/\varphi)=q^\ast$, so $H(Y)=H(S)$.
   - $I(V_1;V_2)=0$, because $V_1$ is constant.
   - Therefore $\Phi=H(S|Y)=(1-q^\ast)h(q^\ast/(1-q^\ast))=\log_2\varphi$, by the computation
     in the gemini attempt.

### Remarks

- In the relaxation of Claim 2, $\Phi$ depends on $P(V_2|S=0)$ and $P(V_1|S=1)$ only through
  the ambiguous masses $P(S=s,V_1=V_2=Y=y)$. These masses are concave and increasing in those
  laws, so for fixed active laws the inner maximization is concave.
- $\log_2\varphi=\max_p h(p)/(1+p)$, which is the Gibbs bound $h(p)-p\log_2\varphi\le\log_2(1+\varphi^{-1})$.
  This suggests an entropy-counting proof of $\Phi^\ast\le\log_2\varphi$, but I did not find one
  (see Dead ends).

## Verification

Reproducible code is in `attempts/mac-noncausal-common-state/code/`. It uses Python 3 with
numpy 2.4 and scipy 1.17, and has no interval arithmetic.

- `cgp_ceiling_theta_scan.py` scans $F(\theta)$ for $\theta\in\{0,1/4,1/2,3/4,1\}$
  (Nelder–Mead, 300 restarts, seed 0). It returns $1, 0.7727, 0.69424191363, 0.7727, 1$.
- `cgp_ceiling_grid.py 121 31` takes 24 s and prints a maximum of $0.694238451$. The run with
  `61 41` gives $0.694156$.
- `cgp_region_search.py 1 2 0 15` and `1 3 1 15` both give $0.6942419$. The script writes a
  `.npy` file of the best parameters.
- `cgp_two_letter_warmstart.py s 0.3` for seeds 1–3 gives $0.6942417$–$0.6942419$ per use.

Not done:

- No rigorous certificate of $\Phi^\ast\le\log_2\varphi$.
- No Lean formalization. The information-theoretic reduction needs CGP-region machinery that
  is not in `InfoTheory.Bridge`.

## Dead ends

1. **Relaxing $H(S|V_1V_2Y)$ too far.**
   - Bounding it by $H(S|Y)$ is too weak: it gives $\Phi\le(H(S|Y)+H(Y|S))/2$, which reaches
     $1$ at independent uniform $(S,Y)$.
   - Dropping $I(S;E|Y)$, with $E=\mathbf 1\{V_1=V_2\}$, from the identity
     $2\Phi=H(S|Y,E)+H(Y|S)-I(S;E|Y)$ gives $0.791$.
   - The superadditivity bound $K\le\phi(\max_y\pi_{0y},\max_y\pi_{1y})$ reaches $1$ when the
     two row maxima sit at different $y$.

   An analytic proof must use the constraint $\sum_yP(V_2=y|S=0)=1$, which these relaxations
   lose.
2. **Cold random-start search of two-letter CGP** stalls at $0.563$, below the product golden
   scheme. Only warm starts are informative.
3. **Weights other than $1/2$** in $\theta\,\text{(A3)}+(1-\theta)\text{(A4)}$ give a strictly
   weaker slice bound: $F(1/4)=F(3/4)=0.7727$.
4. **Interval branch-and-bound** of the five-dimensional slice problem was not attempted. The
   maximizer lies on the boundary, where the $x\log x$ derivatives blow up. Only a bound of the
   form $\log_2\varphi+\delta$ looked feasible this way, and it would need $\sim10^8$ boxes in
   pure Python.

## References

- Prior attempts used:
  - `2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md` (CGP region, slice identity,
    golden scheme);
  - `2026-12-03-codex-attack-mac-state.md` and
    `2026-12-06-claude-opus-5-5-review-switch-collision.md` (upper bound $0.8477$);
  - `2026-12-03-codex-wave-mac-state.md` and `2026-12-02-codex-open-network.md`.
- S. I. Gel'fand and M. S. Pinsker, 1980; A. El Gamal and Y.-H. Kim, *Network Information
  Theory*, 2011, Ch. 7 (functional representation lemma).
- S. Kotagiri and J. N. Laneman, arXiv:cs/0607102. This covers state at some encoders, including
  a binary noiseless MAC.
- A. Zaidi, P. Piantanida, S. Shamai, arXiv:1105.5975 and arXiv:1201.3278.
- W. Wu, S. Vishwanath, A. Arapostathis, arXiv:cs/0606014. This is a MAC with feedback and
  noncausal state at both transmitters, so it is a different model.

**Novelty check.** I searched the web for "multiple access channel common state noncausally
known both encoders capacity binary switch 2024 2025". The hits above are all from 2006–2012,
and none treats the deterministic switch with common state. I found no evaluation of the
optimal CGP sum rate for this channel. The reduction in Claim 1 is elementary, and its novelty
is only in its use here.
