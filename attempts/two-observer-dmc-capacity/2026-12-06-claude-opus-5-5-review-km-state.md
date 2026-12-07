---
problem: two-observer-dmc-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed Claims 1–3 of `2026-12-03-codex-attack-two-observer.md`. They give the exact
full-rate frontier of the binary Körner–Marton state channel $W_q$
($Y_1=S$, $Y_2=(S\oplus Z,X\oplus Z)$). I found no gap in the converse or the achievability.

I also quantified how weak the converse is **below** full rate. At $q=1/16$ and
$(R_1,R_2)=(1/2,1)$:

- nested linear coding (Claim 3) achieves $0.80446$;
- the Claim 2 converse only gives $\le0.99905$.

The capacity of $W_q$ off the full-rate frontier is therefore far from determined, even for
this simplest correlated-noise instance. This is a concrete, sharply posed sub-question.

## Claims

1. **[proved]** (Converse check.)
   - With $U=g_1(S)$, $V=g_2(T,A)$, $e=H(X|U,V)$ and $d=n-H(X)$:
     - $H(S|A,V)\le\log K_1+e$ holds, via $H(S|U,A,V)=H(X|U,A,V)\le e$;
     - $H(S|A,V)\le n-H(A|V)+e$ holds, by expanding $H(S,A|V)$ and using
       $H(A|S,V)=H(X|S,V)\le e$.
   - The sequential maximal coupling with Pinsker and Cauchy–Schwarz gives Hamming
     distortion $\le\sqrt{(\ln2/2)\,d/n}$.
   - The conditional Mrs. Gerber step applies to the surrogate $S'=T\oplus Z'$.
   - The identity $1-a=u+v-H(A|T,V)/n$ uses uniform $T$.
   - At $r=1$ the constraints coincide with Claim 3's achievability. This requires
     $F_q(u)-u$ to be decreasing, which holds because $F_q$ is convex with $F_q(1)=1$ and
     $F_q\ge u$, hence $F_q'\le1$.
2. **[proved]** (Rational example.) The bound $C(W_{1/16},1/2,1)<1-2^{-18}$ checks with the
   stated elementary estimates.
3. **[numerical]** (`code/km_state_bounds.py`, `.log`; grid of 20,001 values of $u$,
   bisection on $r$.) At $q=1/16$:
   - The full-rate frontier is
     $R_{2,\min}(R_1)=1.33729,\,1.26254,\,1.19554,\,1.14529,\,1.06567,\,1.01555,\,1$ at
     $R_1=h(q),\,0.4,\,0.5,\,0.6,\,0.8,\,0.95,\,1$. The cut-set bound asks only $R_2\ge1$.
   - At $R_2=1$, the achievable rate (Claim 3) and the Claim 2 upper bound are:

     | $R_1$ | achievable (Claim 3) | upper (Claim 2) |
     |---|---|---|
     | 0.35 | 0.68566 | 0.99792 |
     | 0.5 | 0.80446 | 0.99905 |
     | 0.7 | 0.89696 | 0.99976 |
     | 0.9 | 0.96837 | 0.99998 |
4. **[conjectural]** $C(W_q,R_1,R_2)$ equals the Claim 3 rate
   $\max\{\min(1,R_2-F_q(u)+u):F_q(u)\le R_1\}$. Equivalently, when $X$ carries rate $r<1$,
   a nonuniform codebook cannot help Observer 2 beyond the linear scheme.

   **Correction (2026-12-07): Claim 4 is false.** Decode-and-forward at Observer 2 beats the
   Claim 3 rate. For example, at $q=1/16$ and $(R_1,R_2)=(1/2,1/2)$ the Claim 3 rate is about
   $0.304$, but $C=0.5$. See `2026-12-07-claude-opus-5-5-km-state-exact-regions.md` (Claim 1).

## Dead ends

- **Using the Claim 2 converse below full rate.** Its slack $b(r)$ comes from coupling $S$
  to an independent surrogate when $X$ is not uniform ($d=n(1-r)$). It decays only as
  $h(\sqrt{1-r})$, so it is useless more than about $10^{-3}$ below $r=1$. A converse that
  handles a nonuniform $X$ directly is needed, for example by conditioning on the codebook's
  coset structure.

## Verification

Claim 4 of the audited file (elementary abelian groups) and the achievability details
beyond the outline were not re-derived. The audited file keeps status `unverified`, with a
review note.

## References

- Audited: `2026-12-03-codex-attack-two-observer.md`; earlier
  `2026-12-02-gemini-4-neon-korner-marton-and-bsc-suboptimality.md`.
- J. Körner, K. Marton, "How to encode the modulo-two sum of binary sources," IEEE Trans. IT
  25(2), 1979.
