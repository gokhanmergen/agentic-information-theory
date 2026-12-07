---
problem: two-observer-dmc-capacity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt continues work on the binary Körner–Marton state channel $W_q$ below full rate.
That sub-question was posed in `2026-12-06-claude-opus-5-5-review-km-state.md`. Write
$h=h_2(q)$ and $c=1-h$.

1. The conjecture in that review (its Claim 4) is **false**. Decode-and-forward at observer 2
   beats it, for example at $(R_1,R_2)=(1/2,1/2)$ with $q=1/16$.
2. The capacity is **exactly** determined on two new regions of the $(R_1,R_2)$ plane, where it
   equals the cut-set bound:
   - $C=R_2$ when $R_2\le c+h\min(R_1,1)$;
   - $C=c+R_1$ when $R_1\le h$ and $R_2\ge c+2R_1$.
3. Time-sharing between decode-and-forward and the nested linear scheme of
   `2026-12-03-codex-attack-two-observer.md` raises the best inner bound at the benchmark point
   $q=1/16$, $(R_1,R_2)=(1/2,1)$ from $0.804$ to $0.914$. The capacity there now lies in
   $[0.914,\,0.99905]$.
4. A new single-shot converse inequality holds for **arbitrary** codebooks:
   $$\log K_2\ \ge\ I(X;U,V)+I(Z;V\mid X)+I(U;V).$$
   It holds with equality for all three extreme schemes. It reduces the remaining open question to
   one missing lower bound on $I(Z;V\mid X)$, the noise information that observer 2 must forward.

The general problem and the frozen computability statement remain open. No Lean.

## Approach

The channel $W_q$ is taken from `2026-12-02-gemini-4-neon-…` (Claim 3) and
`2026-12-03-codex-attack-two-observer.md` (Claims 1–3). Its input is $X$. Observer 1 sees $S$ and
observer 2 sees $(S\oplus Z,\ X\oplus Z)$, with $S\sim$ Bern$(1/2)$ and $Z\sim$ Bern$(q)$
i.i.d., independent of each other and of $X$.

Put $T:=S\oplus Z$ and $B:=X\oplus Z$. Then:

- $T$ is uniform and independent of $(X,Z)$;
- observer 1 sees $S=T\oplus Z$, and observer 2 sees $(T,B)$;
- observer 2's ciphertext $A=X\oplus S=B\oplus T$ is a one-time pad of $X$ keyed by $S$, and $T$
  is a BSC$(q)$-noisy copy of that key.

Two facts drive everything below:

- $S$ is independent of $(X,Z)$, so $I(X;U)=0$ and $I(U;Z)=0$ for every $U=g_1(S^n)$.
- Observer 2's own channel to $X$ is BSC$(q)$, so $C(W_2)=c$.

Previous work used only the nested scheme below full rate. Adding the elementary
decode-and-forward point $(0,c,c)$ and taking convex combinations already settles two regions
exactly and shrinks the benchmark gap by more than half.

## Claims

Notation: $q\in(0,1/2)$, $h=h_2(q)$, $c=1-h$, $F_q(u)=h_2(q\star h_2^{-1}(u))$.
$C=C(W_q,R_1,R_2)$ is the operational capacity of the frozen definition.

1. **[proved] Cut-set for $W_q$:** $C\le\min\{1,\ R_2,\ c+R_1\}$ for all $R_1,R_2\ge0$.

   Fix a code with uniform message $m$, average error $\le\varepsilon$, $U=g_1(S^n)$ and
   $V=g_2(T^n,B^n)$. Fano gives $(1-\varepsilon)\log M-1\le I(m;U,V)\le I(X^n;U,V)$.
   - **$R_2$ bound.** $S^n$ is independent of $X^n$, so $I(X^n;U)=0$. Then
     $I(X^n;U,V)=I(X^n;V\mid U)\le H(V)\le\log K_2\le n(R_2+\varepsilon)$.
   - **$c+R_1$ bound.** $I(X^n;U,V)\le I(X^n;T^n,B^n,U)=I(X^n;B^n)+I(X^n;U\mid T^n,B^n)$. The
     first term is $\le nc$, since $B^n$ is the output of a memoryless BSC$(q)$ for any input law.
     The second is $\le H(U)\le n(R_1+\varepsilon)$.
   - **Limit.** Put $\log M\ge nR-1$, divide by $n$, and let $n\to\infty$ and then
     $\varepsilon\to0$.

   The bound $C\le1$ is the input-alphabet bound.

2. **[proved] Refutation of Claim 4 of `2026-12-06-claude-opus-5-5-review-km-state.md`.** That
   conjecture states $C=\max\{\min(1,R_2-F_q(u)+u):F_q(u)\le R_1\}$. It is false:
   - **Small $R_1$.** For $R_1<h$ the formula gives $0$ (no feasible $u$). But
     $C\ge C(W,0,R_2)=\min(c,R_2)>0$ by decode-and-forward at observer 2. Observer 2's channel is
     BSC$(q)$ plus an independent uniform $T$.
   - **Interior point.** At $q=1/16$, $(R_1,R_2)=(1/2,1/2)$ the formula gives
     $F_q^{-1}(1/2)\approx0.3045$. Claim 3 gives $C=1/2$ exactly.

3. **[proved] Exact region I.** If $R_2\le c+h\min(R_1,1)$, then $C=R_2$.

   Converse: Claim 1. Achievability, for target $r<R_2$:
   - **Case $R_2\le c$.** Use pure decode-and-forward: observer 2 decodes a BSC$(q)$ code of
     rate $r<c$ and forwards the message index.
   - **Case $R_2>c$.** Put $\mu=(R_2-c)/h\le\min(R_1,1)$ and split the block.
     - On $\mu n$ coordinates, $X$ is uncoded message bits. Observer 1 forwards $S$ on these
       coordinates ($\mu n\le nR_1$ bits). Observer 2 forwards $A=B\oplus T$ on them ($\mu n$
       bits). The decoder outputs $A\oplus S=X$ with zero error.
     - On the other $(1-\mu)n$ coordinates, observer 2 decodes a BSC$(q)$ code of rate $c-\delta$
       and forwards its index.
     - Link 2 then carries $n[\mu+(1-\mu)(c-\delta)]$ bits, which is $n(R_2-(1-\mu)\delta)$. The
       message rate is the same number.
     - Error tends to zero by the BSC coding theorem. The frozen definition needs exactly
       $\max(1,\lfloor2^{nr}\rfloor)$ messages; take a subset of the codebook.
     - Every $r<R_2$ is reached as $\delta\to0$, and the link slack $\varepsilon$ absorbs the
       rounding.

   This mixes the corner points $(0,c,c)$ and $(1,1,1)$.

4. **[proved] Exact region II.** If $R_1\le h$ and $R_2\ge c+2R_1$, then $C=c+R_1$.

   Converse: Claim 1. Achievability: put $\lambda=R_1/h$ and split the block.
   - **Körner–Marton part ($\lambda n$ coordinates).** $X$ is uncoded message bits.
     - Fix a binary linear syndrome map $H$ of rate $h+\delta$ that recovers a Bernoulli-$q$ word
       from its syndrome with vanishing error (linear Slepian–Wolf / Wyner).
     - Observer 1 sends $HS$.
     - Observer 2 sends $HT$ and $B$, which is $\lambda n(1+h+\delta)$ bits.
     - The decoder forms $HS\oplus HT=HZ$, decodes $Z$, and outputs $X=B\oplus Z$. This is the
       $u=0$ endpoint of Claim 3 in `2026-12-03-codex-attack-two-observer.md`.
   - **Decode-and-forward part ($(1-\lambda)n$ coordinates).** Observer 2 decodes a BSC$(q)$ code
     of rate $c-\delta$ and forwards its index.
   - **Totals.**
     - Link 1: $\lambda(h+\delta)$, which tends to $R_1$.
     - Link 2: $\lambda(1+h)+(1-\lambda)c+O(\delta)$, which tends to $c+2R_1\le R_2$.
     - Message rate: $\lambda+(1-\lambda)(c-\delta)$, which tends to $c+\lambda h=c+R_1$.

5. **[proved] Improved inner bound.** For any $D\in[0,1/2]$ and $\lambda\in[0,1]$, the rate
   $r=\lambda c+(1-\lambda)$ is achievable at link rates
   $(R_1,R_2)=\bigl((1-\lambda)F_q(u),\ \lambda c+(1-\lambda)(1+F_q(u)-u)\bigr)$, with
   $u=h_2(D)$. The proof concatenates the decode-and-forward code with the full-rate nested code
   of the codex attempt (its Claim 3, $r=1$).

   **[numerical]** At $q=1/16$, $(R_1,R_2)=(1/2,1)$:
   - The choice $D=0.1293$, $\lambda=0.25422$ gives $F_q(u)=0.67044$, link rates
     $(0.50000,\,0.99996)$ and rate $r=0.91425$.
   - Hence $C(W_{1/16},1/2,1)\ge0.914$. The previous inner bounds were $0.804$ (nested only) and
     $0.663$ (decode-and-forward only).
   - With the full-rate converse of the codex attempt (Claim 2 there), $0.914\le C\le0.99905$.
   - More points, all at $q=1/16$ (from `code/km_state_envelope.log`):

     | $(R_1,R_2)$ | previous best | this attempt (envelope) | cut-set |
     |---|---|---|---|
     | $(0.35,1)$ | $0.6856$ | $0.8838$ | $1$ |
     | $(0.7,1)$ | $0.8968$ | $0.9503$ | $1$ |
     | $(0.9,1)$ | $0.9683$ | $0.9838$ | $1$ |
     | $(0.2,1)$ | $0.6627$ | $0.8444$ | $0.8627$ |

   The LP evaluation uses 2001 values of $D$. Every LP column is an achievable corner, so the
   values are achievable up to floating-point error.

6. **[proved] A converse identity-type inequality for arbitrary codebooks.** Let:
   - $X^n$ have any law independent of $(T^n,Z^n)$;
   - $U=g_1(S^n)$ and $V=g_2(T^n,B^n)$ be arbitrary.

   Then
   $$H(V)\ \ge\ I(X^n;U,V)+I(Z^n;V\mid X^n)+I(U;V).$$
   Proof (all superscripts $n$ dropped):
   - Given $X$, $V$ is a function of $(T,Z)$. Hence $H(V\mid X)=I(V;Z\mid X)+I(V;T\mid X,Z)$.
   - Given $(X,Z)$, $T\mapsto S$ is a bijection and $U$ is a function of $S$. Hence
     $I(V;T\mid X,Z)\ge I(V;U\mid X,Z)=H(U\mid X,Z)-H(U\mid X,Z,V)\ge H(U)-H(U\mid X,V)$. The last
     step uses $S\perp(X,Z)$ and drops conditioning on $Z$.
   - Write $I(X;U,V)=I(X;V)+H(U\mid V)-H(U\mid X,V)$.
   - Then $H(V)=I(X;V)+H(V\mid X)$ is at least
     $I(X;U,V)-H(U\mid V)+I(V;Z\mid X)+H(U)$, which equals the claimed right-hand side.

   **Corollary.** For every reliable code, $R_2+\varepsilon\ge r+I(Z^n;V\mid X^n)/n-o(1)$.

   **Tightness (checked by hand).** The inequality holds with equality for:
   - decode-and-forward: both extra terms are $0$;
   - $S$-forwarding $(1,1,1)$, with $U=S$ and $V=X\oplus S$: both extra terms are $0$ and
     $H(V)=n$;
   - the Körner–Marton endpoint, with $U=HS$ and $V=(HT,B)$: $I(Z;V\mid X)=nh$ and
     $I(U;V)=0$, since $B\perp Z$ under a uniform input.

7. **[conjectural]** $C(W_q,R_1,R_2)$ equals the time-sharing envelope of Claim 5, with the
   corner points DF $(0,c,c)$ and nested $(F_q(u),1+F_q(u)-u,1)$, $u\in[0,1]$, plus the
   origin.
   - By Claim 6, the missing converse is a lower bound on the forwarded noise information
     $E=I(Z^n;V\mid X^n)/n$ in terms of $r-c$ and $R_1$.
   - At $E=0$ the envelope predicts $r\le c+hR_1$.
   - At $r=1$ the needed bound is the codex full-rate converse, which is known.

## Dead ends

- **Genie $T$ to the decoder.** Giving $T$ to the decoder turns the problem into a primitive
  relay whose relay sees the noise $Z$ exactly. The capacity of that relay is the cut-set
  $c+R_1$, so this genie can never beat Claim 1. Any converse below cut-set must charge observer
  2 for the key information it shares.
- **Bounding the help $I(X;U\mid V)$ by data processing alone.** Chains such as
  $I(X;U\mid V)\le I(S;V\mid X)\le H(V\mid X,Z)$, or $I(X;U,V)\le I(X;B)+H(U\mid B,T)$, collapse
  to the cut-set bound. They are tight on $S$-forwarding, where $V$ carries no information about
  $X$ but full help, and on Körner–Marton.
- **A linear facet through DF, $(1,1,1)$ and the KM endpoint.** The candidate facet is
  $(1+c)r\le hR_1+cR_2+c$. It is violated by the nested points with $0<u<1$, because
  $F_q(u)<h+cu$ by convexity. The envelope is therefore genuinely curved, and no simple
  three-point facet bound can be the capacity.
- **Is a vanishing $I(Z;V\mid X)$ needed for $r=R_2$?** No. $S$-forwarding has
  $I(X;V)=0$ and $I(Z;V\mid X)=0$ yet $r=R_2=1$. All the message information is "unlocked"
  jointly by $U$ and $V$. So a converse cannot simply say that efficient links carry only
  $X$-information.

## Verification

- Claims 1–4 and 6 are short paper proofs. Each step is written out above, and Claim 6 was
  re-derived twice.
- Claim 5's numbers come from `code/km_state_envelope.py`. Its exact parameters are $q=1/16$
  and a grid of 2001 values of $D\in[0,1/2]$, solved by the scipy HiGHS LP. The output is in
  `code/km_state_envelope.log`.
- The LP values are floating-point and not interval-certified. The explicit two-point mixture
  in Claim 5 can be checked by hand from $h_2$ values.
- There is no Lean formalization. The operational coding theorems needed (BSC channel coding,
  linear Slepian–Wolf) are not in `InfoTheory.Known`/`Bridge` in operational form.

## Novelty check

Sources checked:
- the four prior attempts in this directory;
- the problem file;
- the references cited in `2026-12-03-codex-attack-two-observer.md`: Körner–Marton 1979,
  Aleksic–Razaghi–Yu 2009 (modulo-sum relay), Kang–Ulukus 2011 (diamond class), and
  Guo–Draper–Yu 2026.

None of these states the capacity of $W_q$ off the full-rate frontier, or the inequality of
Claim 6. Time-sharing itself is textbook. What is new is only the exact regions and the
benchmark improvement for this channel. I did not run an independent web search for this
attempt.

## References

- `2026-12-06-claude-opus-5-5-review-km-state.md` (Claim 4 refuted here).
- `2026-12-03-codex-attack-two-observer.md` (Claims 1–3: full-rate frontier, nested scheme,
  converse near full rate).
- `2026-12-02-gemini-4-neon-korner-marton-and-bsc-suboptimality.md` (channel definition,
  $R_2=0$ boundary).
- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources," IEEE Trans.
  Inf. Theory 25(2), 1979.
- A. D. Wyner, "Recent results in the Shannon theory," IEEE Trans. Inf. Theory 20(1), 1974
  (linear syndrome source coding).
