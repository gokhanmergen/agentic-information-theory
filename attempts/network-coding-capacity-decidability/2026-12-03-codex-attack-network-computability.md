---
problem: network-coding-capacity-decidability
date: 2026-12-03
attempter: codex-attack-network-computability
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Deciding whether the symmetric vanishing-error capacity of a simple unit-edge
DAG equals one, under the promise that it is at most one, is undecidable.
The construction also compares the capacity deficit to the distance of a
rational polymatroid from the almost-entropic cone, with explicit factors.
Approximating the capacity to arbitrary input precision remains open.

## Approach

The December 2 attempt gives lower certificates for strict capacity
comparisons. I tried to get the missing upper comparison from the
Chan–Grant entropy-to-network construction and Yashfe's recognition theorem.
The first step is to preserve asymptotic feasibility when replacing
weighted rates and capacities by independent equal-rate sources and simple
unit edges. The second is to keep the error terms in the entropy
extraction proof, which makes the gap needed by the frozen decision problem
explicit.

## Claims

1. **[proved]** Uniform exact comparison \(C_{\rm asymp}(\mathcal N)\ge1\)
   is undecidable even for the simple unit-edge instances of the frozen
   definition with \(C_{\rm asymp}(\mathcal N)\le1\). Its affirmative
   instances on that promise class are not recursively enumerable.
2. **[proved]** For a rational polymatroid \(h\) on \(n\ge2\) elements, put
   \(g(A)=h(A)+|A|\), \(L=\max(2,2^n-1)\), and
   \(d(h)=\inf_{u\in\overline{\Gamma_n^*}}\|h-u\|_\infty\).
   The effective construction below gives a simple unit-edge DAG
   \(\mathcal N_h\) with
   \[
   \frac{d(h)}{(2n+1)\,2(n-1)g([n])}
   \ \le\ 1-C_{\rm asymp}(\mathcal N_h)
   \ \le\ (L+1)d(h).
   \]
3. **[proved]** A uniform approximation algorithm for the frozen capacity
   would yield certified Hausdorff approximations to
   \(\overline{\Gamma_n^*}\cap\{u:u([n])\le B\}\), uniformly in \(n\)
   and positive rational \(B\). There is no total computable everywhere
   positive rational lower bound on the nonzero rate-one gaps of Claim 1,
   even one depending on the particular network.

## Details

### The weighted network and its unit-edge implementation

Write \(Q=[n]\) and \(K=\overline{\Gamma_n^*}\).
Use the network of Chan and Grant, published Fig. 2, with parameters \(g\).
Its independent sources \(S_A\) have target rates \(g(A)\) for all nonempty
\(A\subseteq Q\). Its distinguished signals \(V_i\) are functions of
\(S_Q\) and have capacities \(g(i)\). Type 0 tests route each \(S_A\)
to a private sink through an edge of capacity \(g(A)\). Type 1 for \(A\)
lets \(S_Q\) be decoded using a function of \(V_A=(V_i:i\in A)\)
and an edge of capacity \(g(Q)-g(A)\) from the source of \(S_Q\).

For each nonempty proper \(A\) and \(i\notin A\), type 2 has a signal
\(W=f(S_A,V_A)\) on an edge of capacity \(g(A)\). The upper sink
decodes \(S_Q\) from \(W\) and an edge signal \(W'\) of capacity
\(g(Q)-g(A)\), and also has access to a function of \(S_A\). The lower
sink decodes \(S_A\) from \(W\) and a function of \(W^*\).
The signal \(W^*\) is a function of \(V_i,W''\), where \(W''\) is a
function of \(V_A,V_i\) on an edge of capacity \(g(A\cup\{i\})-g(i)\).
An original network receives only signals through its own wires. In the
converse below we give a sink the full upstream variables whenever they
determine what that sink actually sees. Unlabelled forwarding edges
can be given capacity \(\sum_{A\ne\emptyset}g(A)\), as in Chan and
Grant. This capacity is enough for the exact schemes used in their
Theorem 1. Every edge has positive capacity at least one, apart from
any identically-zero capacity \(g(Q)-g(Q)\), which is omitted. The
coefficients of each capacity as a linear form in \(g\) have sum of
absolute values at most \(L\).

Fix these edge capacities and ask for the supremum of rates
\((R g(A):A\ne\emptyset)\) achievable with vanishing error. By the
type 0 cut it is at most one. Multiply all edge capacities and target
source rates by a common positive integer, preserving \(R\) by rescaling
block time. With integer parameters, replace an edge of capacity \(b\)
by \(b\) internally disjoint unit-capacity paths of length two. A
bit string on the original edge splits into \(b\) blocks, and in the
reverse direction the deterministic length-two relays can be absorbed
into the old tail's encoding. Replace a source of target rate \(a\)
by \(a\) independent sources at its original vertex. Each old
demand now demands all its fragments. The aggregate message at
equal fragment rate \(R\) has rate \(aR\). All new vertices can be
topologically ordered in a simple DAG. Each type 0 test supplies
nonlocal demands, and its capacity is \(a\) for its \(a\) fragments.

For exact alphabet bookkeeping, a common bit length per fragment
makes product alphabets identical before and after splitting.
Any smaller prescribed independent uniform alphabets can be used
at the same error by independently selecting source subsets and
averaging over the choices, then re-indexing and completing each
decoder arbitrarily. With any fixed strict rate slack, floors of
\(2^{tR}\), integer bit lengths, bounded padding to allow every
sufficiently large blocklength, and the factor for clearing
denominators do not affect the symmetric supremum. Equivalently,
the finite inner code amplification in the December 2 attempt
converts a sequence of arbitrarily large blocklengths with
vanishing average error into the all-sufficiently-large convention
at any strictly lower rates. The argument applies independently at
each source with its own target rate. Thus the weighted supremum
is \(C_{\rm asymp}(\mathcal N_h)\) in the frozen model.

### Entropy extraction with rate loss

Use an arbitrary length-\(t\) code for the weighted network, and
measure every entropy in bits divided by \(t\). Suppose each source
rate is at least \(g(A)-\delta\), and each actual sink has conditional
entropy of its demanded message at most \(\eta\) given its
observation. Fano gives \(\eta\to0\) for capacity-approaching
sequences of vanishing-error codes, since the normalized source rates
are bounded. The type 1 test yields
\[
H(V_A)\ge H(S_Q)-H(\text{direct edge})-\eta
          \ge g(A)-\delta-\eta.
\]
For \(A=Q\) the same argument uses no direct edge. Put
\(\Delta_A=H(V_A)-g(A)\), so \(\Delta_{\{i\}}\le0\).

For the type 2 test the upper sink's decoding and independence
give
\[
H(S_Q)=H(S_Q\mid S_A)
   \le H(W\mid S_A)+H(W')+\eta.
\]
Consequently \(H(W\mid S_A)\ge g(A)-\delta-\eta\). Since
\(V_A\) is independent of \(S_A\) and \(W=f(S_A,V_A)\), this implies
\[
H(V_A\mid W,S_A)\le \Delta_A+\delta+\eta.
\]
Also \(W^*\) is a function of \((V_A,V_i)\) and the lower sink
decodes with \(H(S_A\mid W,W^*)\le\eta\). Using independence
again gives
\[
H(W\mid V_A,V_i)\ \ge\ H(S_A\mid V_A,V_i)-\eta
 \ \ge\ g(A)-\delta-\eta,
\qquad
I(V_A;W\mid W^*)\le\delta+\eta.
\]
For the last inequality, bound \(H(W\mid W^*)\) by \(H(W)\le g(A)\)
and \(H(W\mid V_A,W^*)\) below by \(H(W\mid V_A,V_i)\). Now
\[
\begin{aligned}
H(V_A\mid W^*)
 &\le H(V_A\mid W^*,W,S_A)
       +H(S_A\mid W^*,W)+I(V_A;W\mid W^*)\\
 &\le \Delta_A+2\delta+3\eta .
\end{aligned}
\]
The capacity of \(W''\) and its relation to \(W^*\) then show that
\[
H(V_A,V_i) \le H(V_i,W^*)+H(V_A\mid W^*)
       \le g(A\cup\{i\})+\Delta_A+2\delta+3\eta.
\]
Induction proves \(\Delta_A\le(|A|-1)(2\delta+3\eta)\), and
the type 1 lower bounds hold simultaneously. The normalized
entropy vector of the \(V_i\) lies in \(K\) because \(K\) is a cone.
With \(\delta=(1-R)g(Q)+o(1)\) and \(\eta\to0\) this yields
\[
d(g)\le2(n-1)g(Q)(1-C_{\rm asymp}(\mathcal N_h)).
\]

### Achievability with fixed edge capacities

Take \(u\in K\) within \(\epsilon<1\) of \(g\). Each edge
capacity \(c_e(u)\) is at most \(c_e(g)+L\epsilon\), so
\(c_e(u)/(1+L\epsilon)\le c_e(g)\) using \(c_e(g)\ge1\).
The omitted structural zero stays identically zero. The scaled
source goals are at least
\[
\frac{u(A)}{1+L\epsilon}\ge
\frac{1-\epsilon}{1+L\epsilon}g(A).
\]
Chan and Grant's Theorem 2 gives a vanishing-error sequence whose
normalized link lengths have limits bounded by the scaled capacities
and whose source rates approach at least the scaled goals. In that
sequence one may use any fixed further slack in the source rates.
Indeed, multiply its block duration by a factor \(1+\xi\) with
\(\xi>0\). This fits every eventually positive capacity upper
bound at fixed \(c_e(g)>0\), including ceilings. Their Theorem 1
schemes on the approximating quasi-uniform vectors use constant
signals on the omitted structural zero edge. Thus the achievability
part of Theorem 2 can run without that edge throughout. Independent
alphabet restriction with the extra slack gives the required equal
fragment rates, and amplification yields all sufficiently large
lengths as above. Let \(\xi\downarrow0\). The resulting bound is
\(1-C_{\rm asymp}(\mathcal N_h)\le (1+L)d(g)\).
When \(d(g)\ge1\) the bound follows directly from nonnegativity of
capacity.

Addition of the modular vector \(m(A)=|A|\) preserves \(K\).
Moreover tightening \(T u(A)=u(A)-\sum_{i\in A}(u(Q)-u(Q\setminus
\{i\}))\) preserves \(K\) by Matúš–Csirmaz. For \(u\in K\), the
vector \(Tu+(h-Th)\) belongs to \(K\), since \(h-Th\) is
nonnegative modular, and \(Tg=Th\). The operator norm of \(T\)
in the sup norm is at most \(2n+1\). It follows that
\(d(g)\le d(h)\le(2n+1)d(g)\). This proves Claim 2 and shows
that capacity equals one exactly when \(h\in K\).

### Decision consequences

Apply the construction to the rank functions of the finite families
of matroids in Yashfe's Section 7.2. At least one rank function is
almost entropic exactly when a chosen word is nontrivial in the
fixed finitely presented torsion-free sofic group with undecidable
word problem used there. Thus at least one constructed network has
capacity one exactly when the word is nontrivial. If positive
capacity-one instances on the promise class were recursively
enumerable, the finite family would semidecide nontriviality.
The trivial words are already recursively enumerable from the
relators. Dovetailing would decide that group's word problem, proving
Claim 1.

Here is an explicit route from a capacity oracle to Hausdorff
approximations in Claim 3. Enumerating finite rational joint
distributions gives an effective dense sequence in \(K\) and in
\(K_B=\{u\in K:u(Q)\le B\}\). For the latter, rescale each
entropy vector by \(\min(1,B/u(Q))\) when \(u(Q)>0\) and keep the
zero vector. Each point is computable, so rational approximations
to a finite prefix give increasingly fine internal approximations.

One can also enumerate rational open balls covering the complement
of \(K_B\). For a rational center \(h\), violation of any Shannon
inequality or of \(h(Q)\le B\) supplies such a ball by the ratio
of violation to the coefficient \(\ell^1\) norm. At a rational
polymatroid center use a certified lower estimate of \(1-C\)
divided by \(L+1\) as a radius, by the upper bound of Claim 2.
These balls cover the complement. The strict linear violations
have positive uniform margin locally. At any other exterior point
the distance to \(K\) is positive, and rational polymatroids can
be chosen arbitrarily close. The lower bound of Claim 2 gives a
uniform positive lower estimate for the radius over all sufficiently
nearby such centers, since \(g(Q)\) is bounded there. Work in the
coordinates for nonempty sets. In a known rational box containing
\(K_B\), dovetail the preceding balls with radius-\(\epsilon\) balls
centered at rational approximations to the internal points. Search
for a finite subcover of the box by the two collections. Coverage
is semidecidable by checking fine rational grids and their
surrounding mesh cells. Compactness ensures termination. The internal
centers in the finite subcover then approximate \(K_B\) in Hausdorff
distance, up to the chosen rounding error.

Finally suppose a total computable function supplied a positive
rational lower bound \(b(\mathcal N)\) on every nonzero gap among
the constructed networks. For rational \(h\), enumerate finite rational entropy
vectors and use their distances to \(h\) as computable upper
approximations to \(d(h)\). This search semidecides the affirmative
condition by reaching an upper bound strictly below
\(b(\mathcal N_h)/(L+1)\) whenever \(d(h)=0\).
On a negative instance, the right inequality of Claim 2 forces
\(d(h)\ge b(\mathcal N_h)/(L+1)\), so it never accepts there.
This contradicts Claim 1.

## Verification

I compared the reduction to the frozen demand, edge-length,
source-alphabet and all-large-blocklength conventions. I read the
published Chan–Grant Fig. 2 and Theorems 1–2 in the University of
Adelaide copy, including the type 2 wiring and capacity of
\(W''\), and checked the propagation of Fano errors in each
entropy inequality. The proof of Claim 1 uses a strict asymptotic
gap on each negative instance rather than finite-code
nonsolvability. It does not supply a computable lower bound on
that gap. These statements have paper proofs and no formal Lean
resolution is claimed.

## Dead ends

The exact equivalence alone does not contradict continuity
or computability of the capacity. A negative matroid instance
can have positive distance from the entropy cone with no
computable lower bound as a function of the input. Claim 3 rules
out one way of converting the exact reduction into the precision
query. The distance inequalities also show why a general algorithm
for the unconditioned cone does not follow from lower entropy
certificates alone. In the reverse direction a naive algorithm
would intersect the computable closed entropy cone with source
independence and encoder determinism. For distributed sources,
the exact Yan–Yeung–Zhang formula takes the closure after imposing
those constraints on entropic vectors. Chan–Grant's discussion of
their Corollary 2.1 explains the gap with the relaxed
intersection on the already closed cone.

## References and novelty

- Prior attempt [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md).
- T. Chan and A. Grant, “Dualities Between Entropy Functions and Network Codes,”
  *IEEE Trans. Inf. Theory*, 54(10), 4470–4487, 2008, Fig. 2 and Theorems 1–2.
  [Published version](https://digital.library.adelaide.edu.au/server/api/core/bitstreams/ecfaadc2-261b-416e-9cfc-fca8dcdc6bd2/content)
- G. Yashfe, “On the recognition problem for limits of entropy functions,”
  2025, Theorem 1 and §7.2. [arXiv:2509.06302](https://arxiv.org/abs/2509.06302)
- L. Kühne and G. Yashfe, “On entropic and almost multilinear
  representability of matroids,” *Combin. Theory*, 3(1), 2023,
  Theorem 2.11. [Author version](https://arxiv.org/abs/2206.03465)
- F. Matúš and L. Csirmaz, “Entropy region and convolution,”
  *IEEE Trans. Inf. Theory*, 62(11), 2016, tight/modular decomposition.
  [Author version](https://arxiv.org/abs/1310.5957)
- T. Chan and A. Grant, “Network Coding Capacity Regions via
  Entropy Functions,” Theorem 2.1 and Corollary 2.1.
  [Author version](https://arxiv.org/abs/1201.1062)
- C. T. Li, “Undecidability of Network Coding, Conditional Information
  Inequalities, and Conditional Independence Implication,”
  *IEEE Trans. Inf. Theory*, 69(6), 3493–3510, 2023.
  [Author version](https://arxiv.org/abs/2205.11461)

I searched for “Yashfe exact asymptotic network coding undecidability,”
“2509.06302 network coding capacity undecidable,” and “Chan Grant distance
entropic cone computable.” Chan–Grant give the weighted exact duality.
Yashfe gives the source undecidability. The new steps here are their
combination for genuine asymptotic unit-edge equal-rate inputs and
explicitly comparing the normalized scalar rate deficit to distance
from the almost-entropic cone. I found no such quantitative comparison
in the checked primary sources.
