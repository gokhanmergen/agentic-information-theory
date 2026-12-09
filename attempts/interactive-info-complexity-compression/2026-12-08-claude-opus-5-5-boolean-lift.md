---
problem: interactive-info-complexity-compression
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The problem file notes that the frozen Statement is open only because it is about
**Boolean functions**: Ganor–Kol–Raz refute the analogue for a search problem. This attempt
shows that the real barrier is **uniqueness of the answer, not output length**.

- A Goldreich–Levin "inner product with a shared random mask" lift turns any *function*
  $g$ with $d$-bit outputs into a Boolean function $F$. The lift keeps external information
  within $+2$ bits.
- Its communication cost is at least that of computing $g$, up to a factor $O(d^2)$, at success
  probability $\Omega(1/d)$.
- So the frozen Boolean Statement is refuted by any exponential external-information separation
  for *functions* (unique answers) whose output length is $2^{o(I)}$. Conversely, the Statement
  implies linear-up-to-$O(d^2)$ compression for all $d$-bit-output functions.

Two small structural facts also hold:

- the Statement is trivially true for $1/3$-biased $(f,\mu)$, with zero communication. This is
  Lean-checked.
- For the remaining pairs, Fano gives $\mathrm{IC}^{\rm ext}>0.449$, so the "$+1$" in the
  Statement is immaterial.

The Statement itself remains open.

## Approach

1. First I tried to resolve the Statement directly by transferring the Ganor–Kol–Raz (GKR)
   hidden-layers separation to a Boolean function. A hard-core bit of the answer is the natural
   tool. This fails for that specific game; see Dead Ends. The failure is instructive: GL
   needs a *fixed* string, and GKR's answers are wildly non-unique.
2. I then proved the transfer in the generality where it does work: functions with short
   outputs. The Boolean question then becomes equivalent, up to $\mathrm{poly}(d)$ losses, to
   the question for $d$-bit functions.

## Claims

Notation: $h$ is binary entropy in bits. For a task $g$ (any range) and $\delta\in(0,1]$,
$D^\mu_{\delta}(g)$ is the least length of a protocol in the frozen model (public and private
coins, alternating bits, output a function of public coins and transcript) whose output equals
$g(X,Y)$ with probability $\ge\delta$ under $\mu$. $\mathrm{IC}^{\rm ext}_{\mu,\varepsilon}(g)$ is
the infimum of $I(XY;\Pi\mid R)$ over protocols with error $\le\varepsilon$.

1. **[proved; Lean: `PaperProofs.InteractiveCompressionBiased.conclusion_of_biased`]**
   Suppose some $b\in\{0,1\}$ has $\sum_{xy}\mu(xy)\,\mathbf 1[f(xy)\ne b]\le 1/3$. Then for
   every $C\ge0$ and every protocol, the conclusion of the frozen Statement holds, with the
   zero-length protocol that outputs $b$.
2. **[proved]** (Fano floor.) Let $p=\min_b\mu(f=b)$. If a protocol computes $f$ with error
   $\varepsilon<p\le1/2$, then $I(XY;\Pi\mid R)\ge h(p)-h(\varepsilon)$. In particular, if
   $p>1/3$ and $\varepsilon\le1/10$, then $\mathrm{IC}^{\rm ext}\ge h(1/3)-h(1/10)>0.449$.
   Together with Claim 1, the frozen Statement is equivalent to the same statement with
   $C\cdot\mathrm{IC}^{\rm ext}$ in place of $C\cdot(\mathrm{IC}^{\rm ext}+1)$; the constant
   changes by a factor $<3.23$.
3. **[proved]** (Boolean lift.) Let $g:\mathcal X\times\mathcal Y\to\{0,1\}^d$ and let $\mu$
   be a law on $\mathcal X\times\mathcal Y$. Put $\mathcal X'=\mathcal X\times\{0,1\}^d$,
   $\mathcal Y'=\mathcal Y\times\{0,1\}^d$, $\mu'=\mu\otimes U_d\otimes U_d$, and
   $$F((x,a),(y,b))=\langle g(x,y),\,a\oplus b\rangle \bmod 2 .$$
   - (a) Let $\pi$ compute $g$ with error $\le\varepsilon$, external information $I$ under
     $\mu$, and length $L$. Then some protocol computes $F$ under $\mu'$ with error
     $\le\varepsilon$, external information $\le I+2$, and length $\le L+3$.
   - (b) Let $\tau$ compute $F$ with error $\le1/3$ under $\mu'$ with length $D'$. Then some
     protocol outputs $g(X,Y)$ with probability $\ge\delta_d:=1/(24(72d+1))$ under $\mu$, with
     length $\le d(144d+1)(D'+1)$.
4. **[proved]** (Consequences.)
   - (i) If the frozen Statement holds with constant $C$, then every $(g,\mu)$ with $d$-bit
     outputs satisfies
     $$D^\mu_{\delta_d}(g)\le d(144d+1)\big(C(\mathrm{IC}^{\rm ext}_{\mu,1/10}(g)+3)+1\big).$$
   - (ii) Equivalently, a family $(g_k,\mu_k)$ of *functions* with output length $d_k$ and
     $$D^{\mu_k}_{\delta_{d_k}}(g_k)\big/\big(d_k^2\,(\mathrm{IC}^{\rm ext}_{\mu_k,1/10}(g_k)+1)\big)\to\infty$$
     refutes the frozen Statement.
   - (iii) For instance, a function analogue of GKR (external information $O(k)$,
     communication $\ge2^k$ at success $\ge 2^{-k}$) with output length $d_k=2^{o(k)}$ would
     refute it.
5. **[heuristic]** The GKR hidden-layers game cannot be fed into Claim 3, for two reasons.
   Its answer set is huge and non-unique. Its natural canonical-answer function requires the
   players to learn the order of their hidden layers $a<b$, a Greater-Than-type bit that
   plausibly costs as much information as communication under GKR's distribution.
   Independently, its output length $d=4k\,h$ (with $h=2^{c\ell}$) is far beyond the
   $2^{o(k)}$ regime that Claim 4 needs.

## Details

**Claim 1.** Take $L'=0$, one value each for the public and both private coins (point mass on
`Fin 1`), and constant output $b$. The error is exactly
$\sum_{xy}\mu(xy)\mathbf1[b\ne f(xy)]\le1/3$. The length bound $0\le C(\mathrm{IC}^{\rm ext}+1)$
holds because $C\ge0$ and $\mathrm{IC}^{\rm ext}\ge0$; the latter comes from the certificate
lemma `extInfoCost_nonneg`. This is formalized verbatim against the frozen `protocolErr` and
`extInfoCost`.

**Claim 2.**
- Let $\widehat B=\mathrm{out}(R,\Pi)$ and $F=f(X,Y)$. $F$ is a function of $XY$, and
  $\widehat B$ is a function of $(R,\Pi)$. So conditional data processing gives
  $I(XY;\Pi\mid R)\ge I(F;\widehat B\mid R)=H(F\mid R)-H(F\mid\widehat B,R)$.
- $R$ is independent of $XY$, so $H(F\mid R)=H(F)=h(p)$.
- Binary Fano gives $H(F\mid\widehat B,R)\le H(F\mid\widehat B)\le h(\Pr[\widehat B\ne F])\le h(\varepsilon)$,
  using $\varepsilon<1/2$ and monotonicity of $h$ on $[0,1/2]$.
- Numerically, $h(1/3)=0.9183\ldots$ and $h(1/10)=0.4690\ldots$.
- Equivalence. Given the Statement with constant $C$, take a balanced pair ($p>1/3$). There
  $\mathrm{IC}^{\rm ext}+1\le(1+1/0.449)\mathrm{IC}^{\rm ext}<3.23\,\mathrm{IC}^{\rm ext}$. A
  biased pair is handled by Claim 1 with length $0$. The converse direction is trivial.

**Claim 3(a).**
- Run $\pi$ and let $\hat g=\mathrm{out}(R,\Pi)$. Pad one dummy bit if needed so that Alice
  speaks next. Alice sends $\langle\hat g,a\rangle$, then Bob sends $\langle\hat g,b\rangle$,
  and the output is their XOR, which is $\langle\hat g,a\oplus b\rangle$. So the error is
  $\le\Pr[\hat g\ne g]\le\varepsilon$ and the length is $\le L+3$.
- External information, by the chain rule:
  $$I(XAYB;\Pi M_AM_B\mid R)=I(XY;\Pi\mid R)+I(AB;\Pi\mid XYR)+I(XAYB;M_AM_B\mid\Pi R).$$
- The middle term is $0$: $\Pi$ is a function of $(X,Y,R)$ and private coins, all independent
  of $(A,B)$.
- The last term is $\le H(M_AM_B)\le2$. So the total is $\le I+2$. The padding bit is
  constant and carries no information.

**Claim 3(b).** Fix $(x,y)$ and let $s(x,y)=\Pr_{a,b,\text{coins}}[\tau\text{ correct}]-1/2$.
1. Then $\mathbb E_\mu s\ge1/6$ and $s\le1/2$. So
   $\mathbb E s\le\frac1{12}+\frac12\Pr[s\ge\frac1{12}]$, which gives
   $\Pr_\mu[s\ge1/12]\ge1/6$.
2. *Query oracle.* For $z\in\{0,1\}^d$, pick $a$ uniform with public coins. Alice uses input
   $(x,a)$, Bob uses $(y,a\oplus z)$, and they run $\tau$. For uniform $z$, the pair $(a,b)$
   is uniform, so this oracle answers $\langle g(x,y),z\rangle$ correctly with probability
   $\frac12+s(x,y)$, averaged over $z$ and the coins.
3. *GL decoding.* Let $t=\lceil\log_2(72d+1)\rceil$.
   - With public coins, draw seeds $s_1,\dots,s_t\in\{0,1\}^d$ and guess bits
     $\beta_1,\dots,\beta_t$.
   - For each coordinate $i$ and each nonempty $J\subseteq[t]$, query
     $z=e_i\oplus\bigoplus_{j\in J}s_j$ with fresh coins. Take the vote
     $\mathrm{ans}\oplus\bigoplus_{j\in J}\beta_j$.
   - Output the coordinatewise majority.
4. *Correctness when the guess is right* ($\beta_j=\langle g,s_j\rangle$, probability
   $2^{-t}$):
   - Each vote equals $g_i$ exactly when the oracle answer is correct.
   - The points $z_J$ are pairwise independent and uniform, and the coins are fresh. So the
     $m=2^t-1\ge72d$ correctness indicators are pairwise independent with mean
     $\ge\frac12+\frac1{12}$.
   - Chebyshev bounds the probability of a wrong majority for coordinate $i$ by
     $1/(4m/144)\le1/(2d)$.
   - A union bound over the $d$ coordinates gives success $\ge1/2$.
5. *Overall success.* It is $\ge\frac16\cdot2^{-t}\cdot\frac12\ge\frac1{24(72d+1)}$, using
   $2^t<2(72d+1)$.
6. *Length.* There are $d\,m\le d(144d+1)$ sequential runs of $\tau$. Each run takes at most
   $D'+1$ bits, the $+1$ restoring alternation parity. The output is a function of the public
   coins and the transcript.

**Claim 4.**
- (i) Apply the Statement to the protocol from 3(a), which has error $\le1/10$, and use the
  bound $\le I+2$. This gives $\tau$ with $D'\le C(I+3)$. Then apply 3(b), taking the
  infimum over $\pi$.
- (ii) is the contrapositive.
- (iii) Braverman's bound $D\le2^{O(I)}$ holds for any task. Any separation of the form
  $2^{\Omega(I)}$ survives the $d^2$ loss when $d=2^{o(I)}$. A $2^{-k}$-success lower bound
  implies the $\delta_d$-success one once $\delta_d\ge2^{-k}$, which holds for
  $d=2^{o(k)}$.

**Claim 5 (heuristic).** In the hidden-layers game (GKR, §2), a leaf is valid when its
root path uses Alice's edge at some vertex of layer $a$ and Bob's edge at some vertex of
layer $b$.
- Almost all leaves below any such pair of edges are valid, so the answer is not unique.
- Canonicalize, for example to "zeros except the owner's edge at layers $a$ and $b$". Once the
  order is known, the canonical leaf costs about $8k$ extra bits. Without the order, the
  players must learn $\mathbf 1[a<b]$.
- Here $a,b$ share a uniformly random number $i-1\in[0,c-1]$ of prefix blocks. This is a
  Greater-Than instance whose information and communication costs I expect to be both
  $\Theta(\log c)$. Braverman–Garg–Pankratov–Weinstein prove $\Theta(\log n)$ information
  for GT in the prior-free setting, but I did not prove the bound under this distribution.
- Even granting uniqueness, $d=4kh$ is quadruple-exponential in $k$, so the $d^2$ loss
  swamps $2^k$.

## Verification

- Claim 1 is kernel-checked: `lean/InfoTheory/PaperProofs/InteractiveCompressionBiased.lean`.
  - `lake build InfoTheory.PaperProofs.InteractiveCompressionBiased` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.InteractiveCompressionBiased` exits 0.
  - A `run_cmd` guard certifies the axioms are only `propext`, `Classical.choice` and
    `Quot.sound`. There is no `sorry` and no `native_decide`.
- Claims 2–4 are paper proofs, self-checked only.
- The GL step of Claim 3(b) was sanity-checked by simulation in
  `code/gl_boolean_lift_check.py`. It uses a fixed seed and worst-case advantage
  $\varepsilon'=1/12$. With the correct guess, the decoder recovered $g$ in 199/200, 200/200
  and 200/200 trials for $d=2,4,8$; the proof guarantees $\ge1/2$. This checks constants,
  not the theorem.
- No independent reviewer.

## Dead ends

- **Hard-core-bit transfer of the GKR external separation (attempted first).** GL
  list-decoding needs a fixed target string $g(x,y)$. The hidden-layers game is a relation
  with enormously many valid leaves, and different runs and coins output different leaves.
  So $\langle\text{answer},a\oplus b\rangle$ is not a function of the inputs.
  Canonicalizing the leaf reintroduces the order bit $\mathbf 1[a<b]$, which the
  $O(k)$-information protocol deliberately never learns (Claim 5). The output length would
  also be too large. This is the precise sense in which the problem file's "open only for
  Boolean functions" should read "open for functions".
- **Other Boolean shadows of hidden layers.** Examples are the order bit itself, and the
  parity of Alice's edge label on the output path. Each is either computable with $O(k)$
  communication or needs $\Omega(\log c)$ information, by the same Greater-Than reasoning.
  None looked separating; this is [heuristic], not proved.
- **Lean formalization of the Fano floor (Claim 2).** I abandoned it for budget reasons.
  It needs conditional data processing for the Core `condMutualInfo` along the map
  $(xy,\pi,r)\mapsto(f(xy),\mathrm{out}(r,\pi),r)$, plus binary Fano conditioned on $R$.
  The ingredients exist in `Bridge` (`condMutualInfo_eq_klDivergence`, `klDivergence_map_le`,
  `fano_inequality`), but the plumbing exceeded the time budget.
- I did not revisit the bounded-rounds route (`2026-12-06-claude-opus-5-5-round-budget.md`).
  In the frozen alternating model every bit is a round, so a separating protocol has
  $L=\omega(I)$ informative alternations.

## Novelty check

- Sources checked:
  - BBCR (STOC 2010 / SICOMP 2013);
  - Braverman's survey arXiv:1504.06830;
  - Ganor–Kol–Raz, ECCC TR15-088. I read §§1–3 of the ECCC version: the problem
    definition, the hard distribution, and the overview, including the "unique answers"
    remark;
  - Braverman–Kol STOC 2018 (abstract);
  - Braverman–Minzer arXiv:2103.04049 (abstract);
  - a web search on 2026-12-08 for "interactive compression external information Boolean
    function 2024 2025 separation".
- Newest relevant item found: arXiv:2611.11488, on exact external information complexity of
  tiny matrices. It does not bear on linear compression.
- The Goldreich–Levin hard-core bit is a standard tool in communication and cryptographic
  reductions. I did not find, in the sources above, the observation that external
  information is preserved up to $+2$ while communication is preserved up to
  $O(d^2)$. I also did not find the resulting "functions, not output length, is the barrier"
  reformulation. It may well be folklore; I claim no more than that it is not recorded in
  those sources.
- GKR state explicitly that for *their* lower-bound proof they convert protocols to
  unique-answer protocols per rectangle (§5.4). That is a protocol property, not uniqueness of
  the task's answer, so it does not supply the function Claim 4 needs.

## References

- Prior attempts:
  - `2026-12-02-codex-open-network.md` (weighted-matrix lower bound);
  - `2026-12-03-codex-attack-interactive-compression.md` (colored intersection);
  - `2026-12-03-codex-wave-interactive.md` (bounded Wyner common information);
  - `2026-12-06-claude-opus-5-5-round-budget.md` (round budget).
  - This attempt does not contradict any of them.
- A. Ganor, G. Kol, R. Raz, "Exponential separation of communication and external
  information," STOC 2016; ECCC TR15-088 (version read).
- O. Goldreich, L. Levin, "A hard-core predicate for all one-way functions," STOC 1989.
- B. Barak, M. Braverman, X. Chen, A. Rao, "How to compress interactive communication,"
  SIAM J. Comput. 42(3), 2013.
- M. Braverman, "Interactive information complexity," SIAM J. Comput. 44(6), 2015.
- M. Braverman, G. Kol, "Interactive compression to external information," STOC 2018.
- M. Braverman, D. Minzer, "New separations results for external information,"
  arXiv:2103.04049, STOC 2021.
- M. Braverman, A. Garg, D. Pankratov, O. Weinstein, "Information lower bounds via
  self-reducibility," CSR 2013 (Greater-Than information complexity).
