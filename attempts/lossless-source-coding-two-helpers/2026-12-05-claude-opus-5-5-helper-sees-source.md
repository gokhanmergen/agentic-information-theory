---
problem: lossless-source-coding-two-helpers
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Merge the main encoder with helper 1 and run the Ahlswede–Körner–Wyner converse against
helper 2. This gives a general outer bound:
$R_0+R_1\ge H(X|U)$, $R_2\ge I(Y_2;U)$ with $U-Y_2-X$, and symmetrically with the roles
swapped. The outer bound is **tight whenever $X$ is a function of $Y_1$**, i.e. one helper
observes the source. Then the rest of $Y_1$ is useless, the region is a one-helper region in
the pooled rate $R_0+R_1$, and the weighted rate
$R^*=\min_{U-Y_2-X}\ \min(\alpha_0,\alpha_1)H(X|U)+\alpha_2 I(Y_2;U)$ is computable for all
weights. This adds a class to the computable cases recorded in this folder: independent
helpers, $Y_2=f(Y_1)$, and helper weights at least the main encoder's weight. I also flag a
possible overstatement in the problem file about "degraded helpers". The general problem is
not resolved.

## Approach

The prior attempts settle the regimes where a helper is at least as expensive as the main
encoder, plus two structural classes. The hard regime is
$\alpha_0>\max(\alpha_1,\alpha_2)$. In that regime it matters whether a helper can take over
the main encoder's job. When helper 1 sees $X$, it can, and the problem collapses.

## Claims

1. **[proved]** (General outer bound.) For every 3-DMS, every achievable $(R_0,R_1,R_2)$
   satisfies $R_0+R_1\ge H(X|U)$ and $R_2\ge I(Y_2;U)$ for some $U$ with $U-Y_2-X$ and
   $|\mathcal U|\le|\mathcal Y_2|+1$. The same holds with indices 1 and 2 exchanged.
   *Proof.* Fix codes with $\Pr[\hat X^n\ne X^n]\to0$, and let $\epsilon_n\to0$ be the Fano
   term. Then
   $$n(R_0+R_1)\ge H(M_0,M_1)\ge I(X^n;M_0M_1\mid M_2)\ge H(X^n|M_2)-n\epsilon_n
   =\sum_i H(X_i\mid U_i)-n\epsilon_n,$$
   with $U_i=(M_2,X^{i-1})$. Also
   $$nR_2\ge I(M_2;Y_2^n)=\sum_i I(M_2,Y_2^{i-1};Y_{2i})=\sum_i I(M_2,Y_2^{i-1},X^{i-1};Y_{2i})\ge\sum_i I(U_i;Y_{2i}).$$
   The middle equality holds because, given $Y_2^{i-1}$, $X^{i-1}$ is independent of
   $(Y_{2,i}^n)$ and hence of $(M_2,Y_{2i})$. That uses only the fact that the pairs
   $(X_i,Y_{2i})$ are i.i.d.; $Y_1$ never enters.
   The Markov chain $U_i-Y_{2i}-X_i$ holds because $M_2$ is a function of $Y_2^n$, and
   $X_i$ is independent of $(Y_2^{n\setminus i},X^{i-1})$ given $Y_{2i}$. Finish with a
   uniform time-sharing variable $Q$ folded into $U=(U_Q,Q)$. The cardinality bound comes from
   the support lemma: preserve $P_{Y_2}$ ($|\mathcal Y_2|-1$ constraints) plus two
   functionals. ∎
2. **[proved]** (Helper sees the source.) If $X=f(Y_1)$ almost surely, the region is
   exactly
   $$\mathcal R=\{(R_0,R_1,R_2):\ R_0+R_1\ge H(X|U),\ R_2\ge I(Y_2;U)\ \text{for some } U-Y_2-X,\ |\mathcal U|\le|\mathcal Y_2|+1\}.$$
   It depends on $Y_1$ only through $X$.
   *Achievability.* Helper 2 sends a covering index of $U^n$ at rate
   $I(Y_2;U)+\delta$. Encoders 0 and 1 both know $X^n=f(Y_1^n)$. They draw a common
   random hash of $X^n$ at rate $R_0+R_1>H(X|U)$; encoder 0 sends its first $nR_0$ bits
   and encoder 1 the remaining $nR_1$ bits. The decoder recovers $X^n$ by Slepian–Wolf
   decoding with side information $U^n$. A random-coding argument removes the common
   randomness, and time sharing is absorbed into $U$.
   *Converse.* Claim 1. ∎
3. **[proved]** (Weighted rate.) Under $X=f(Y_1)$, for all positive weights,
   $$R^*(P;\alpha)=\min_{U-Y_2-X,\ |\mathcal U|\le|\mathcal Y_2|+1}\ \min(\alpha_0,\alpha_1)\,H(X|U)+\alpha_2\,I(Y_2;U).$$
   This is the one-helper Ahlswede–Körner weighted optimum. It equals
   $\min(\alpha_0,\alpha_1)H(X)$ whenever $\alpha_2\ge\min(\alpha_0,\alpha_1)$, because
   $I(Y_2;U)\ge I(X;U)$.
   *Proof.* Minimize a linear functional over the region of Claim 2. Only $R_0+R_1$ is
   constrained, so put all of it on the cheaper encoder. ∎
4. **[sketch]** $R^*$ in Claim 3 is computable from rational $(P,\alpha)$. The domain is the
   compact set of channels $P_{U|Y_2}$ with $|\mathcal U|\le|\mathcal Y_2|+1$. The objective
   is uniformly continuous there, with an explicit modulus: for entries perturbed by $\le\eta$,
   entropy changes by at most $K\,\eta\log(1/\eta)$, where $K$ depends only on the alphabet
   sizes (Fannes-type bound). A grid of mesh $\eta$, evaluated with outward-rounded interval
   arithmetic, gives an enclosure of width $O(\eta\log 1/\eta)$, which decides every
   promise-gap query. Hence the frozen `Statement`'s machine exists *restricted to* inputs
   with $X=f(Y_1)$ or $X=f(Y_2)$, which is a decidable property of the input. This does not
   resolve the frozen statement, which quantifies over all sources.
5. **[heuristic]** The problem file's "What is known" says the degraded case $X-Y_1-Y_2$ is
   "completely solved by Ahlswede–Körner (1975) and Wyner (1975)". I could not confirm this.
   The prior attempt `2026-12-03-codex-attack-two-helpers.md` (Claim 3) proves its formula
   only as an *outer bound* for the stochastic chain. It proves equality for $Y_2=f(Y_1)$ and
   for the regime $\alpha_1\le\alpha_2$. Claim 2 above covers a further sub-case, namely
   $X=f(Y_1)$, which implies $X-Y_1-Y_2$. For a stochastic chain with
   $\alpha_0>\alpha_2>\alpha_1$, I do not know a matching achievability. The natural
   Berger–Tung scheme needs helper 1's auxiliary $V$ to be independent of $U$ given $Y_1$,
   while the outer bound allows $V$ to depend on $U$. I recommend that a reviewer check the
   problem file's claim against Ahlswede–Körner and Wyner 1975.

## Details

Claim 2 shows a general principle: whenever helper $j$ can compute $X$, it is a perfect
substitute for the main encoder, so only the pooled rate matters. The same argument handles
$X=(X',X'')$ with both parts functions of $Y_1$. It does *not* handle $X=(f_1(Y_1),f_2(Y_2))$,
which contains distributed Slepian–Wolf with helpers and Berger–Tung-type gaps.

## Verification

Self-checked. The converse steps are the textbook one-helper argument (El Gamal–Kim,
Theorem 10.2) with $(M_0,M_1)$ treated as one message. No independent reviewer.

## Dead ends

- **Extending Claim 2 to $X=(f_1(Y_1),f_2(Y_2))$.** Encoder 0 then has no unique role
  beyond what each helper can do, but the decoder must combine two distributed parts. The
  resulting region contains the Slepian–Wolf-with-helpers structure, where Berger–Tung
  tightness is open. The merge trick only yields the two separate outer bounds of Claim 1.
- **A literature search for post-2024 two-helper results** (2026-12-05) found only
  single-helper or many-help-one work, such as arXiv:2601.07797 and arXiv:1701.06416, and no
  new converse.

## References

- R. Ahlswede, J. Körner, "Source coding with side information and a converse for degraded
  broadcast channels," IEEE Trans. IT 21(6), 1975.
- A. D. Wyner, "On source coding with side information at the decoder," IEEE Trans. IT 21(3),
  1975.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge, 2011, Ch. 10.
- Prior attempts in this folder: `2026-12-02-codex-open-quantum.md` and
  `2026-12-03-codex-attack-two-helpers.md`.
- Novelty: Claims 1–3 are elementary and very likely folklore. They are recorded here because
  the catalog's list of computable classes did not contain them. No priority is claimed.
