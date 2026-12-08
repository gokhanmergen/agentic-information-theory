---
problem: network-coding-zero-error-vs-vanishing-error
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The coset dichotomy of [`2026-12-05-claude-opus-5-5-coset-dichotomy.md`](2026-12-05-claude-opus-5-5-coset-dichotomy.md)
now has a Lean proof, and I extend it from group codes to **quasi-uniform** codes. In a
quasi-uniform network code, every (sink, demanded source) pair is decoded either with zero error
or with error probability at least $1/2$. So vanishing-error rates of quasi-uniform codes are
zero-error rates. Both the abstract counting lemma and the group version are kernel-checked in
`InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy`.

I also restate the problem as an **error-exponent boosting** question. Codex's product-restriction
lemma gives $C_0(\mathcal N)=\sup\{R:\ R \text{ is achievable with error exponent } E>(K-1)R\}$.
Concatenation gives every rate below $C_\varepsilon$ some positive exponent. So the open problem
is whether a small positive error exponent can always be raised above $(K-1)R$ at the same rate.
The general directed acyclic question remains open.

## Approach

I first tried to resolve the problem directly, looking for a reason why an $\varepsilon$-code could
not be "approximately decodable" at a sink. For algebraic codes, the conditional law of the
demanded symbol given the sink's view is uniform on a fiber of constant size. That structure only
needs **quasi-uniformity**, the setting of Chan–Grant (2014) and of Chan–Grant–Britz's
quasi-uniform codes. Quasi-uniformity is closed under products, and it contains every
group-characterizable code. I could not extend the dichotomy to general codes; see Dead ends. So
I made the strongest dichotomy I could prove machine-checkable. Then I recorded what the
existing expurgation lemma says once it is phrased in terms of exponents.

## Claims

Notation: $\Omega$ is a finite sample space with the uniform law. For a network code, $\Omega$ is
the set of message tuples $[M]^K$. The view of sink $v$ is
$Y_v(w)=$ (the symbols on its incoming edges, its local messages). The demanded symbol is
$X_i(w)=w_i$. The pair $(X,Y)$ is **quasi-uniform with parameters $(a,b)$** if every nonempty
fiber of $Y$ has $a$ elements and every nonempty fiber of $(X,Y)$ has $b$ elements. A network
code is a **quasi-uniform code** if the joint law of all source and edge symbols under uniform
messages is quasi-uniform: every sub-collection is uniform on its support. Then every pair
$(X_i, Y_v)$ is quasi-uniform.

1. **[proved, Lean]** (Counting lemma.) If $(X,Y)$ is quasi-uniform with parameters $(a,b)$,
   every decoder $d$ satisfies $\#\{\omega: d(Y\omega)=X\omega\}\cdot a\le|\Omega|\cdot b$. So the
   success probability is at most $b/a$. MAP decoding attains $b/a$.
2. **[proved, Lean]** (Quasi-uniform dichotomy.) For a quasi-uniform pair, exactly one of two
   things holds:
   - $X$ is a function of $Y$, so some decoder is always correct;
   - $2b\le a$, so every decoder is correct on at most half of $\Omega$.

   In a quasi-uniform network code, each pair $(v,i)$ is therefore decoded with zero error or
   with error at least $1/2$. A quasi-uniform code with joint block error below $1/2$ can be
   decoded with zero error at every demanding sink, using the same encoders.
   Consequently $C^{\rm qu}_\varepsilon(\mathcal N)=C^{\rm qu}_0(\mathcal N)\le C_0(\mathcal N)$.
   Here $C^{\rm qu}_\varepsilon$ is defined with quasi-uniform codes at each blocklength.
3. **[proved, Lean]** (Coset dichotomy, formal version of Claim 1 of the 2026-12-05 attempt.)
   Let $G$ be a finite group with subgroups $H$ and $K$. Let $d$ be a decoder that depends on
   $g$ only through $gH$, meaning $d(gh)=d(g)$ for all $h\in H$.
   - If $H\not\le K$, then $d(g)=gK$ for at most $|G|/2$ elements $g$.
   - If $H\le K$, then $gK$ is a function of $gH$.

   For several demanded pairs, a joint error count below $|G|/2$ forces $H_p\le K_p$ for every
   pair $p$. The proof is a one-line injection: right multiplication by any $h\in H\setminus K$
   maps correct elements to incorrect ones.
4. **[proved]**, given Claim 1 of `2026-12-03-codex-attack-edge-removal.md`, re-proved below.
   (Exponent characterization of $C_0$.) Fix a network with $K\ge2$ sources. Say that $R$ is
   *$E$-achievable* if for all large $t$ there are length-$t$ codes with
   $M_t=\max(1,\lfloor2^{tR}\rfloor)$ messages and joint error at most $2^{-tE}$. Then
   $$C_0(\mathcal N)=\sup\{R\ge0:\ R\text{ is }E\text{-achievable for some }E>(K-1)R\}.$$
   More precisely, if $R$ is $E$-achievable then every $R'<\min(R,E/(K-1))$ is zero-error
   achievable, without changing any edge encoder. Hence `Statement` is equivalent to: for every
   network and every $R<C_\varepsilon(\mathcal N)$, the rate $R$ is $E$-achievable for some
   $E>(K-1)R$.
5. **[sketch]** (Every vanishing-error rate has a positive exponent.) Fix
   $R<C_\varepsilon(\mathcal N)$ and $\delta>0$. Then some rate $R'\ge R(1-\delta)-o(1)$ is
   $E$-achievable for some $E>0$, where $E$ depends on $R$, $\delta$ and the inner code.
   Together with Claim 4, the open problem becomes an **exponent-boosting** question. Can a
   positive exponent always be raised above $(K-1)R$ with negligible rate loss? The answer is
   yes for co-located sources (Chan–Grant; Langberg–Effros), for quasi-uniform codes (Claim 2:
   error below $1/2$ already gives an infinite exponent), and on the source-chain class of the
   2026-12-06 attempt.

## Details

**Claim 1.** Let $T=Y(\Omega)$. Partition $\Omega$ by the value of $Y$, so $|\Omega|=|T|a$. The
success set $S=\{d(Y)=X\}$ meets the fiber $Y^{-1}(y)$ in $\{\omega: Y\omega=y,\ X\omega=d(y)\}$.
This set is empty or equal to one $(X,Y)$-fiber, so it has at most $b$ elements. Hence
$|S|\le|T|b$ and $|S|a\le|T|ab=|\Omega|b$. MAP decoding picks any $x$ whose fiber is nonempty,
which attains $b$ per $Y$-fiber. ∎

**Claim 2.** Suppose $Y\omega_1=Y\omega_2$ but $X\omega_1\ne X\omega_2$. The $(X,Y)$-fibers of
$\omega_1$ and $\omega_2$ are disjoint, each has $b$ elements, and both lie in the same
$Y$-fiber of size $a$. So $2b\le a$. Combine with Claim 1: $2|S|b\le|S|a\le|\Omega|b$, and
$b\ge1$, so $2|S|\le|\Omega|$.

For a network code, $Y_v$ and $(W_i,Y_v)$ are sub-collections of the code's symbols. In a
quasi-uniform code each is uniform on its support. Since messages are uniform, its fibers in
$[M]^K$ all have the same size. The joint error is at least the error for any one pair. So joint
error below $1/2$ forces every demanded $W_i$ to be a function of $Y_v$.

Products of quasi-uniform distributions are quasi-uniform (Chan–Grant 2014, Lemma 3.2, stated
for rank functions). So the class is closed under the time-sharing and concatenation used to
pass between blocklengths. ∎

*Examples beyond linear codes.* Chan–Grant–Britz (2013) note that quasi-uniform codes include linear and almost affine codes. Coset codes over nonabelian groups are quasi-uniform. So are
Latin-square codes, for example the butterfly with the XOR replaced by a quasigroup operation
$x\circ y$. Every pair and the triple $(x,y,x\circ y)$ is then uniform on its support. I did not
check which quasi-uniform network codes fail to be group-characterizable, so I make no strictness
claim for the network-code class.

**Claim 3.** Pick $h\in H\setminus K$, and let $g$ be correct, so $d(g)=gK$. Then
$d(gh)=d(g)=gK\ne ghK$, because $(g)^{-1}(gh)=h\notin K$. So $g\mapsto gh$ injects the correct set
into its complement. If $H\le K$, then $ghK=gK$ for $h\in H$. ∎

**Claim 4.**
- *Upper bound.* A zero-error code has error $0\le2^{-tE}$ for every $E$, so every zero-error rate
  $R$ is $E$-achievable with $E=(K-1)R+1$. That gives $\le$.
- *Lower bound.* This is Claim 1 of `2026-12-03-codex-attack-edge-removal.md`, which I re-checked.
  1. Take a length-$t$ code with success set $G\subseteq[M]^K$ and $|G^c|\le\varepsilon M^K$.
     Choose independent uniform $r$-subsets $T_1,\dots,T_{K-1}$ of $[M]$, where
     $\varepsilon r^{K-1}\le1/2$.
  2. Each last-source message $w_K$ that fails for some tuple in $T_1\times\dots\times T_{K-1}$
     contributes at least one error tuple. The expected number of error tuples in
     $T_1\times\dots\times T_{K-1}\times[M]$ is $|G^c|(r/M)^{K-1}\le\varepsilon Mr^{K-1}\le M/2$.
     So some choice leaves at least $M/2$ good last-source messages.
  3. Restrict each source to its subset and relabel. The encoders and decoders are unchanged,
     so locality holds, and the code is zero-error with $\min(r,\lceil M/2\rceil)$ messages per
     source.
  4. With $\varepsilon=2^{-tE}$ and $r=\lfloor2^{(tE-1)/(K-1)}\rfloor$, this exceeds
     $\lfloor2^{tR'}\rfloor$ for all large $t$ whenever $R'<\min(R,E/(K-1))$.

  So each such $R'$ is zero-error achievable in the frozen "for all large $t$" sense. If
  $E>(K-1)R$, every $R'<R$ qualifies. Taking suprema gives the equality. The equivalence with
  `Statement` uses $C_0\le C_\varepsilon$. ∎

**Claim 5 (sketch).**
1. Take an inner code of length $t$ and error $\varepsilon$ at rate $R$. Use $n$ inner blocks.
   In block $j$, each source applies an independent uniformly random permutation
   $\pi^j_i$ of $[M]$.
2. Source $i$ maps its message to a codeword of a Gilbert–Varshamov outer code
   $\mathcal C\subseteq[M]^n$ with relative distance $\delta$ and rate $1-\delta-o_M(1)$ in
   $\log M$ units.
3. Each sink inner-decodes each block. It then minimum-distance decodes each demanded outer
   codeword.
4. Fix a message tuple. The per-block inner input tuples are independent and uniform over the
   random permutations, so the block failure indicators are i.i.d. with mean at most
   $\varepsilon$. The outer decoding is correct unless at least $\delta n/2$ blocks fail. That
   probability is at most $2^{-nD(\delta/2\Vert\varepsilon)}$ for $\varepsilon<\delta/2$.
5. Average over the permutations and fix good ones. Pad to fill intermediate blocklengths. This
   gives exponent $D(\delta/2\Vert\varepsilon)/t>0$ at rate $R(1-\delta)-o(1)$.

This is the outer-code argument of Langberg–Effros (2011, Claim 2.1). I state it only as a sketch
because I did not write out the padding and rounding bookkeeping.

## Verification

- Claims 1–3 are kernel-checked: `lean/InfoTheory/PaperProofs/NetworkCodingQuasiUniformDichotomy.lean`
  (namespace `InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy`).
  - Theorems: `success_mul_le`, `two_mul_le_of_not_functional`, `quasiUniform_dichotomy`,
    `coset_dichotomy`, `coset_decodable` and `subgroup_le_of_joint_error_lt_half`.
  - `lake build InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy` exits 0.
  - A `run_cmd` guard rejects any axiom other than `propext`, `Classical.choice` and
    `Quot.sound`. The proofs use no `sorry` and no `native_decide`.
- What the Lean does **not** cover: the step from "quasi-uniform network code" to "each pair
  $(W_i,Y_v)$ is quasi-uniform", which is immediate from the definition. It also does not cover
  the link to the frozen `MultiSourceDAG` code shape. The formal lemmas are stated for an
  abstract sample space, view and target.
- Claim 4 is a short paper proof, re-derived from the codex lemma. Claim 5 is a sketch.
- No independent reviewer.

## Dead ends

- **Dichotomy for general codes.** The step from vanishing error to an error-$\ge 1/2$ dichotomy
  needs constant-size conditional fibers.
  - General codes can be decoded with error exactly $1/t$, which can never be repaired to zero
    error at the same encoders and full rate. See Claim 2 of `2026-12-02-codex-open-codes.md` and
    Claim 2 of `2026-12-03-codex-attack-edge-removal.md`.
  - So no fiber-counting argument at fixed encoders can close the general problem.
- **"Nearly quasi-uniform" robustness.** I tried to prove that if fiber sizes vary by at most a
  factor $c$, then error below $1/(2c)$ forces zero error. This fails.
  - The dichotomy is per $Y$-fiber, and the fibers with non-functional $X$ can carry an
    arbitrarily small fraction of the mass.
  - For example, take $Y$-fibers that are all of size $a$ or $a/2$. Let only a vanishing
    fraction of them be confusable. The error is then small but positive.
  - Uniformity across fibers is exactly what quasi-uniformity supplies and what approximation
    destroys.
- **Approximating $\overline{\Gamma^*}$ by quasi-uniform codes.** This is the same obstruction as
  in the 2026-12-05 attempt. Chan's density of scaled quasi-uniform or group vectors only gives
  approximate demand constraints, and by Claim 2 those mean error $\ge1/2$. Exactness of $C_D$
  is the open content.
- **Boosting the exponent by concatenation.** Outer coding over $n$ inner blocks multiplies the
  per-block failure probability only through a binomial tail. The resulting exponent is about
  $(\delta/2)\log(1/\varepsilon)/t$, which is *smaller* than the inner exponent. It never reaches
  $(K-1)R$ unless the inner exponent already does.
  - The binding constraint is the union bound over $M^{2}$ codeword pairs: $tR$ bits per block
    against a failure tail of at most about $\log(1/\varepsilon)$ bits per block.
  - So concatenation cannot do the boosting in Claim 5. Gemini's chain coordination
    (2026-12-06, Claim 2) is the only known boosting mechanism beyond co-location, and it uses
    spare path capacity between source vertices.

## Novelty check

- **Where I looked.**
  - Chan–Grant, IEEE T-IT 2014 (arXiv:1201.1062). Its §III uses quasi-uniform variables for
    zero-error constructions, and Lemma 3.1 notes that conditional laws are uniform. Its §IV
    proves the linear-code equivalence through the $1-1/q$ error floor.
  - Langberg–Effros, Allerton 2011 and IEEE T-IT 2020.
  - Web searches for "quasi-uniform codes network coding zero-error decoding error
    probability", and for edge removal and zero-error results from 2024–2026. Neither search
    found any new resolution.
  - All four prior attempts in this folder.
- **What is new and what is not.**
  - The conditional-uniformity fact behind Claim 1 is implicit in Chan–Grant. I found the
    *dichotomy* stated only for linear codes (Chan–Grant §IV) and for group codes (the
    2026-12-05 attempt).
  - The quasi-uniform statement is a routine generalization. Its value here is that it is
    machine-checked and pins down the class of codes that cannot separate $C_0$ from
    $C_\varepsilon$.
  - Claim 4 is a reformulation of the codex lemma. Its exponent-boosting framing is not stated
    in the sources I read, but Langberg–Effros's error-reduction statements (2011, §V) are
    closely related.

## What remains open

- The full directed acyclic question.
- Whether a positive error exponent can always be raised above $(K-1)R$ (Claims 4–5). Even
  raising it above $R$ for $K=2$ incomparable source vertices would be new.
- Whether every $\varepsilon$-achievable rate is approached by quasi-uniform codes that meet
  the decoding constraints **exactly**. By Claim 2 this would settle the problem.

## References

- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edge-removal.md` (Claim 1 used in Claim 4), `2026-12-05-claude-opus-5-5-coset-dichotomy.md` (Claims 1–2 formalized here), `2026-12-06-gemini-4-neon-causal-binning-terminal-collapse.md`.
- T. Chan, A. Grant, "Network coding capacity regions via entropy functions," IEEE Trans. Inf. Theory 60(9):5347–5374, 2014 (arXiv:1201.1062).
- T. Chan, A. Grant, T. Britz, "Quasi-uniform codes and their applications," IEEE Trans. Inf. Theory 59(12):7915–7926, 2013.
- T. H. Chan, R. W. Yeung, "On a relation between information inequalities and group theory," IEEE Trans. Inf. Theory 48(7), 2002.
- M. Langberg, M. Effros, "Network coding: Is zero error always possible?" Allerton 2011 (arXiv:1102.3162); IEEE Trans. Inf. Theory 66(2):900–913, 2020.
