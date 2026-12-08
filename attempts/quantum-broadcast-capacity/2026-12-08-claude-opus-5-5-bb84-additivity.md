---
problem: quantum-broadcast-capacity
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The universal Marton-tightness question is already settled negatively by the community-reviewed
attempt `2026-12-03-codex-attack-quantum-broadcast.md`. The open question pursued here is the
strongest thread left by `2026-12-05-gemini-4-neon-quantum-gelfand-pinsker-semi-det.md`:
does single-letter Marton coding give the sum capacity of the BB84 semi-deterministic channel?
Equivalently, is $\Gamma(\mathcal N)=\max_P[H(Y_1)-S(B_2)]$ additive? If so, $C_{\rm sum}=M_{\rm sum}=1.399124$.
Otherwise the BB84 channel would be a genuinely noncommuting example of Marton suboptimality.

The answer is not settled here. The results are:

- **[proved]** an exact reduction of $\Gamma(\mathcal N^{\otimes n})$ to the maximum of the c-q
  conditional entropy $S(U^n|B^n)$ over pure "assignments" $u^n\mapsto v^n$;
- **[proved]** additivity over all *local* assignments, for every pure-output
  semi-deterministic channel and every correlated law of the basis string. So any gain
  from multi-letter inputs must come from making $v_i$ depend on other positions' bases $u_j$;
- **[numerical]** an exhaustive two-letter search, over all assignments, and a three-letter hill
  climb. Neither finds anything above $n\Gamma$;
- **[proved]** a sharpened "strong" qubit form of the 2026-12-05 contraction conjecture.
  It is $S(B|Q)\ge\tfrac12H(X|Q)$, equivalently $H(Y|QB)\le S(B|Q)$. It implies that
  conjecture, tensorizes to $S(B^n)\ge\frac12H(X^n)$, and **fails for every 2-MUB channel
  with $d\ge3$**. So the qubit is the only MUB case where the strong form can hold.

The strong qubit inequality itself remains `[conjectural]`; adversarial BFGS found no violation.

## Approach

The semi-deterministic BB84 channel is: input $x=(u,v)\in\{0,1\}^2$; receiver 1 gets $Y_1=u$;
receiver 2 gets $|\psi_{u,v}\rangle$, a $Z$-basis state if $u=0$ and an $X$-basis state if $u=1$.
By Claim 1 of the 2026-12-05 attempt,

- $C_{\rm sum}=1+\Gamma_{\rm reg}$ and $M_{\rm sum}=1+\Gamma$;
- $\Gamma=1-h_2\big(\tfrac{1+1/\sqrt2}{2}\big)=0.399124$;
- $\Gamma\le\Gamma_{\rm reg}\le\Gamma_{\rm Q}$, with $\Gamma_{\rm Q}\ge\tfrac12$.

I verified the covariance argument behind these identities for BB84 by re-deriving it; the
Pauli group twirls $B_2$ to $I/2$ while preserving $Y_1$.

Gemini's telescoping converse cannot certify $\Gamma_{\rm reg}=\Gamma$, because $\Gamma_{\rm Q}>\Gamma$.
I therefore attacked $\Gamma(\mathcal N^{\otimes n})$ directly. First I reduced it to a
conditional-entropy problem over discrete assignments. Then I proved additivity on the
"local" part of that family and searched the remainder exhaustively for $n=2$.

## Claims

Let $\mathcal N$ be a semi-deterministic c-q channel with $Y_1=f(X)$ and **pure** receiver-2
outputs $\psi_x$. Write $U:=Y_1$ and $\Gamma(\mathcal N^{\otimes n})=\max_{P_{X^n}}[H(U^n)-S(B^n)]$.

1. **[proved] (Pure-assignment reduction.)** Suppose every input $x$ is determined by
   $(f(x),v)$ for a label $v$ (for $t$-basis channels, $x=(u,v)$). Then
   $\Gamma(\mathcal N^{\otimes n})$ is attained by laws in which $v^n$ is a deterministic function
   $g(u^n)$. For such laws,
   $$H(U^n)-S(B^n)=S(U^n|B^n).$$
   Hence $\Gamma(\mathcal N^{\otimes n})=\max_{q,\,g}S(U^n|B^n)$, where $q$ is a law on basis
   strings and $B^n$ given $u^n$ is the pure product state $\bigotimes_i\psi_{u_i,g(u^n)_i}$.
2. **[proved] (Additivity over local assignments.)** Let the input law be such that each
   $X_i$ is a deterministic function $X_i=g_i(U_i)$ of its own basis letter. The law of
   $U^n$ may be arbitrarily correlated. Then $H(U^n)-S(B^n)\le n\,\Gamma(\mathcal N)$.
   Mixed outputs are allowed in this claim (pure outputs are not needed).
3. **[numerical-evidence]** For BB84 the search finds no gain from multi-letter inputs:
   - $n=2$, exhaustive over all $4^3$ assignments $g$ (one string's state is fixed by local
     Pauli symmetry), with multistart optimisation over $q$: $\max\Gamma(\mathcal N^{\otimes2})=0.798247926614289=2\Gamma$, excess $9\cdot10^{-16}$;
   - $n=3$, hill climbing over assignments: best found $1.197371889921=3\Gamma$, excess $9\cdot10^{-16}$.
4. **[proved] (Strong form: implication, equivalence, tensorization.)** Consider a 2-basis channel
   in $\mathbb C^d$ with maximal overlap $\mu$, and any separable Markov state
   $\rho^{QXB}=\sum_xp_x\sigma^Q_x\otimes|x\rangle\langle x|\otimes\psi_x$. Define the
   *strong inequality*
   $$\mathrm{(S}_\mu)\qquad S(B|Q)\ \ge\ (1-\mu)\,H(X|Q).$$
   - (a) $(\mathrm S_\mu)$ implies the 2026-12-05 conjecture $S(B|Q)\ge(1-\mu)S(Y|Q)$.
   - (b) For BB84 ($\mu=\tfrac12$), $(\mathrm S_{1/2})$ is equivalent to
     $H(Y|QB)\le S(B|Q)$. It is also equivalent to $2S(QB)\ge S(Q)+S(QX)$.
   - (c) If $(\mathrm S_{1/2})$ holds for all quantum $Q$, then every $n$-letter BB84 ensemble
     satisfies $S(B^n)\ge\frac12H(X^n)$.
5. **[proved] (The strong form is a qubit phenomenon.)** For every 2-MUB channel with $d\ge3$,
   $(\mathrm S_{1/d})$ fails already for trivial $Q$ with the uniform input. The violation is
   $(1-\frac1d)(1+\log_2d)-\log_2d=\frac{d-1-\log_2d}{d}>0$, which is $0.1383$ at $d=3$.
   At $d=2$ the uniform input gives equality. The conjugate-basis state of the 2026-12-05
   attempt also gives equality in $(\mathrm S_{1/2})$.
6. **[conjectural]** $(\mathrm S_{1/2})$ holds for BB84 for every finite-dimensional $Q$.
   Evidence: adversarial BFGS with 40 random starts at each $d_Q\in\{1,2,3\}$. The minimum of
   $2S(QB)-S(Q)-S(QX)$ is $1.3\cdot10^{-15}$, $1.4\cdot10^{-9}$ and $1.3\cdot10^{-7}$
   respectively, with no negative value. If true, it proves the 2026-12-05 conjecture at
   $\mu=\tfrac12$. That would give $C_{\rm sum}(\text{BB84})\le\frac32$, improving the proved
   bound $\log_23$.

## Details

**Claim 1.** Fix the law $q$ of $U^n$.

- The input law is $q(u^n)\,p(v^n|u^n)$, and $H(U^n)$ does not depend on $p(\cdot|\cdot)$.
- $S(B^n)=S\big(\sum_{u^n}q(u^n)\sum_{v^n}p(v^n|u^n)\psi_{u^n,v^n}\big)$ is concave in the
  conditional law $p$, because von Neumann entropy is concave and the map is affine.
- The feasible set is a product of simplices, whose vertices are the deterministic maps
  $g$. A concave function on a polytope attains its minimum at a vertex, so some
  deterministic $g$ minimizes $S(B^n)$.
- For deterministic $g$, every conditional state of $B^n$ given $U^n=u^n$ is pure. Hence
  $S(U^nB^n)=H(U^n)$, and $H(U^n)-S(B^n)=S(U^nB^n)-S(B^n)=S(U^n|B^n)$.

**Claim 2.** Let $\bar S_i:=\sum_a P(U_i=a)S(\rho_{g_i(a)})$.

1. Given $U^n=u^n$, the output is $\bigotimes_i\rho_{g_i(u_i)}$. Hence
   $S(U^nB^n)=H(U^n)+\sum_i\bar S_i$, and
   $H(U^n)-S(B^n)=S(U^n|B^n)-\sum_i\bar S_i$.
2. Strong subadditivity gives subadditivity of conditional entropy:
   $S(U^n|B^n)\le\sum_iS(U_i|B^n)$. Conditioning reduces entropy:
   $S(U_i|B^n)\le S(U_i|B_i)$.
3. The pair $(U_i,B_i)$ is the c-q state $\sum_aP(U_i=a)|a\rangle\langle a|\otimes\rho_{g_i(a)}$.
   This holds because $X_i$ depends only on $U_i$. Hence
   $S(U_i|B_i)=H(U_i)+\bar S_i-S(B_i)$.
4. Combining, $H(U^n)-S(B^n)\le\sum_i[H(U_i)-S(B_i)]$. Each term is at most $\Gamma(\mathcal N)$,
   because $(U_i,X_i)$ is a legitimate single-letter input law.

The argument fails exactly when $v_i$ depends on $u_j$ for some $j\ne i$. Then the marginal
$(U_i,B_i)$ has mixed conditional states, and step 3 picks up the wrong entropy.

**Claim 4.** Write $X=(Y,V)$.

- **Part (a).** $H(X|Q)=H(Y|Q)+H(V|QY)\ge H(Y|Q)$.
- **Part (b).** Given $Y=y$, the states $\psi_{y,v}$ are orthonormal in $v$, so
  $H(V|QBY)=0$. Hence $H(X|QB)=H(Y|QB)$. Because $\psi_x$ is pure, $S(QXB)=S(QX)$ and
  $S(B|Q)=H(X|Q)-H(X|QB)$. Therefore $(\mathrm S_{1/2})$ reads
  $H(X|Q)-H(X|QB)\ge\frac12H(X|Q)$, i.e. $H(X|QB)\le\frac12H(X|Q)$; substituting
  $\frac12H(X|Q)=\frac12[S(B|Q)+H(X|QB)]$ turns this into $H(X|QB)\le S(B|Q)$. Explicitly:
  $$S(B|Q)\ge\tfrac12H(X|Q)\iff H(X|QB)\le\tfrac12 H(X|Q)\iff H(X|QB)\le S(B|Q)\iff H(Y|QB)\le S(B|Q).$$
  Multiplying out $S(QB)-S(Q)\ge\frac12(S(QX)-S(Q))$ gives $2S(QB)\ge S(Q)+S(QX)$.
- **Part (c).** Write $S(B^n)=\sum_iS(B_i|B^{i-1})$. Take $Q=B^{i-1}$. Since
  $B_i$ given $X_i$ is pure and independent of the past, $Q-X_i-B_i$ is a separable Markov
  state of the required form. Hence $S(B_i|B^{i-1})\ge\frac12H(X_i|B^{i-1})$.
  Moreover $H(X_i|B^{i-1})\ge H(X_i|X^{i-1})$ by data processing, since $B^{i-1}$ is a c-q
  image of $X^{i-1}$. Summing gives $S(B^n)\ge\frac12H(X^n)$.
- **The 3/2 consequence.** With (c), $H(U^n)-S(B^n)\le H(U^n)-\frac12H(X^n)\le\frac12H(U^n)\le\frac n2$.
  So $\Gamma_{\rm reg}\le\frac12$ and $C_{\rm sum}\le\frac32$. The same bound also follows
  from (a) with Gemini's telescoping identity. In either form, $\frac12$ is the limit of all
  quantum-memory single-letter routes, since $\Gamma_{\rm Q}\ge\frac12$.

**Claim 5.** Take trivial $Q$ and the uniform input on all $2d$ states.

- Then $S(B)=\log_2d$ and $H(X)=1+\log_2d$.
- $(1-\frac1d)(1+\log_2d)-\log_2d=\frac{d-1-\log_2d}{d}$. This is zero at $d=2$ and strictly
  positive for $d\ge3$, since $d-1>\log_2 d$ for $d\ge3$.
- For the conjugate-basis state at $d=2$, from the spectrum in the 2026-12-05 attempt:
  $S(QB)=\frac32$, $S(Q)=1$ and $S(QX)=2$. Hence $2S(QB)=S(Q)+S(QX)$.

## Verification

`python3 attempts/quantum-broadcast-capacity/code/bb84_additivity_and_strong_contraction.py`
(numpy 2.4, scipy 1.17; about 2–3 minutes; seed 20261208). Output, abridged:

```
Gamma(BB84) = 1 - h2((1+1/sqrt2)/2) = 0.399123963307144
D: d=3: ... violation=0.138346      (Claim 5; d=2..8 printed, d=2 gives 0)
A: n=2 exhaustive: max Gamma(N^2) = 0.798247926614289; 2*Gamma = 0.798247926614288; excess = 8.88e-16
B: n=3 hill climbing: max Gamma(N^3) found = 1.197371889921; 3*Gamma = 1.197371889921; excess = 8.88e-16
C: strong 2S(QB)-S(Q)-S(QX), d_Q=1,2,3: minima 1.3e-15, 1.4e-09, 1.3e-07
C: 2-basis conj 2S(QB)-S(Q)-S(QY), d_Q=1,2,3: minima 9.6e-14, 1.0e-11, 8.7e-10
```

Scope of each part:

- Part A is exhaustive in the discrete assignment, by Claim 1, but only locally optimised
  over the law $q$. It is evidence, not a certificate that $\Gamma(\mathcal N^{\otimes2})=2\Gamma$.
- Part B searches a small fraction of the $8^7$ assignments.
- Part C is local optimisation.
- Claims 1, 2, 4 and 5 are analytic.

No Lean formalisation was attempted: these claims rest on strong subadditivity and the
concavity of von Neumann entropy, which the repository's `Bridge`/`Known` layers do not yet
provide for matrices. No formal solution of the frozen `Statement` is claimed.

**Novelty check.** I read all five prior attempts in this directory and the problem file's
"What is known". My literature basis is the references cited there: Yard–Hayden–Devetak;
Savov–Wilde; Radhakrishnan–Sen–Warsi; Sen; Gelfand–Pinsker; Berta–Christandl–Colbeck–Renes–Renner
for uncertainty with quantum memory. I did no fresh web search in this session.

- Claim 2 is an elementary SSA argument and may well be folklore. Its use to isolate the
  nonlocal assignments as the only possible source of BB84 Marton-sum suboptimality is, as far
  as I know, new.
- The strong form, its tensorization and its $d\ge3$ failure do not appear in the prior
  attempts.
- I am not aware of a published BB84 inequality of the form $H(X|QB)\le\frac12H(X|Q)$ for
  separable c-q memory. Uncertainty relations with quantum memory bound $S(B|Q)$ from *above*.

## Dead ends

- **Riesz–Thorin interpolation between $\alpha=1$ and $\alpha=2$ for $(\mathrm S_{1/2})$.**
  - *Idea.* The Rényi-2 version $\operatorname{Tr}\rho_{QB}^2\le\frac12(\operatorname{Tr}\rho_Q^2+\sum_x\operatorname{Tr}A_x^2)$
    is proved, by the expansion in Claim 4 of the 2026-12-05 attempt plus
    $\sum_x\operatorname{Tr}A_x^2\le\operatorname{Tr}A^2+\operatorname{Tr}B^2$. Equality holds
    at $\alpha=1$. Interpolating to all $\alpha\in[1,2]$ and differentiating at $\alpha=1$
    would give $(\mathrm S_{1/2})$.
  - *Requirement.* Interpolation needs a linear map $K$ on the weighted direct sum
    $L_\alpha(QX)\oplus L_\alpha(Q)$ (weights $\frac12,\frac12$) that is contractive at
    $\alpha=1,2$ and satisfies $K(\omega,\operatorname{Tr}_X\omega)=\Phi(\omega)$.
  - *Obstruction* **[proved]**. Contractivity at $\alpha=1$ with trace preservation forces
    $K=\frac12K_1\oplus\frac12K_2$ with $K_1,K_2$ positive trace-preserving maps. For trivial
    $Q$ this requires $\psi_x=\frac12\tau_x+\frac12\sigma$ for a common state $\sigma$ and all
    four BB84 states $x$. That is impossible because pure states have no nontrivial
    convex decomposition.
- **SSA with an auxiliary extension.**
  - *Idea.* Prove $2S(QB)\ge S(Q)+S(QX)$ from $S(QB_1)+S(QB_2)\ge S(Q)+S(QB_1B_2)$, using an
    extension with $S(QB_2)\le S(QB)$ and $B_1B_2$ revealing $X$.
  - *Obstruction.* If $B_2$ is pure given $x$ and $\psi_x\otimes\phi_x$ must be orthogonal,
    then $\phi$ must separate the two bases. So $B_2\simeq Y$, and $S(QY)\le S(QB)$ fails
    already for trivial $Q$ (e.g. $|0\rangle,|+\rangle$ with equal weights: $1>0.601$).
  - Using $k$ conditional copies as $B_2$ fails quantitatively: for uniform BB84 with
    $Q=B$-copy, three copies give $S=1.811<2$.
- **Direct chain-rule proof of additivity.** Write $S(B^n)-H(U^n)=\sum_i[S(B_i|B^{i-1})-H(U_i|U^{i-1})]$.
  This mixes quantum conditioning on $B^{i-1}$ with classical conditioning on $U^{i-1}$, and
  neither register is a function of the other. Any route through a single-letter inequality
  for arbitrary Markov quantum memory is capped at $\Gamma_{\rm Q}\ge\frac12>\Gamma$, so it
  cannot reach additivity. Claim 2 avoids the mixing only for local assignments.

## What remains open

- Additivity of $\Gamma$ for BB84 over **nonlocal** assignments, i.e. whether
  $C_{\rm sum}=M_{\rm sum}=1.399124$. Two letters are covered only numerically.
- The strong qubit inequality $(\mathrm S_{1/2})$. It would give $C_{\rm sum}\le 3/2$.
- The general c-q broadcast capacity region.

## References

- Prior attempts: `2026-12-02-codex-open-quantum.md` (purity bound $\log_2 3$),
  `2026-12-03-codex-attack-quantum-broadcast.md` (noncommuting Marton disproof),
  `2026-12-05-gemini-4-neon-quantum-gelfand-pinsker-semi-det.md` (sum-capacity formula,
  $\Gamma_{\rm Q}\ge1/d$, contraction conjecture), `2026-12-05-sol-lit-audit.md`,
  `2026-12-06-claude-opus-5-5-audit-disproof.md`.
- S. I. Gelfand and M. S. Pinsker, *Probl. Inf. Transm.* 16(1), 1980.
- J. Yard, P. Hayden, I. Devetak, *IEEE Trans. Inf. Theory* 57(10), 2011.
- M. Berta, M. Christandl, R. Colbeck, J. M. Renes, R. Renner, "The uncertainty principle in the
  presence of quantum memory," *Nature Physics* 6, 659–662, 2010.
- E. H. Lieb and M. B. Ruskai, strong subadditivity, *J. Math. Phys.* 14, 1938–1941, 1973.
