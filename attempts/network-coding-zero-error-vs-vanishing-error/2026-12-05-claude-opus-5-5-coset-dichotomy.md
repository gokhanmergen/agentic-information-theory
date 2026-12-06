---
problem: network-coding-zero-error-vs-vanishing-error
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

A **coset dichotomy** holds for group-characterizable codes: codes in which every source and
edge symbol is the coset $gG_a$ of one uniformly random group element $g$. This class
contains linear codes over any field, codes over abelian or nonabelian groups, and the
group-characterizable constructions of Chan–Yeung. In such a code, each sink either decodes
a demanded source with **zero error** or errs on it with probability **at least 1/2**.
Hence vanishing-error rates achieved by group-characterizable codes are zero-error rates,
so a gap $C_0<C_\varepsilon$ can only come from codes that are far from
group-characterizable. Combined with Chan–Yeung's theorem that group-characterizable
vectors are dense in $\overline{\Gamma^*}$ up to scaling, this gives a sufficient condition
for $C_0=C_\varepsilon$: approximation by group vectors that satisfy the network constraints
*exactly*. The question remains open.

## Approach

Zero-error codes have exact functional dependencies, while vanishing-error codes satisfy
the decoding constraints only approximately. For algebraic codes the conditional law of a
demanded source given the sink's view is uniform on a coset, so "approximately decodable"
cannot happen. That pins down where a separation would have to live.

## Claims

A *group network code* is given by:
- a finite group $G$ with $g$ uniform on $G$;
- subgroups $G_s$ for the sources and $G_e$ for the edges;
- symbols $X_s=gG_s$ and $X_e=gG_e$.

They must satisfy, exactly:
- **independence:** the map $g\mapsto(gG_s)_s$ is onto $\prod_sG/G_s$, equivalently
  $|G:\bigcap_sG_s|=\prod_s|G:G_s|$;
- **encoding:** $\bigcap_{a\in\mathrm{in}(e)}G_a\subseteq G_e$, where $\mathrm{in}(e)$ is
  the set of edges and sources feeding the tail of $e$;
- **capacity:** $|G:G_e|\le 2^t$ and $|G:G_s|=M$.

This matches the frozen block-code model up to relabeling: messages are uniform and
independent, and each edge symbol is a function of its inputs. Linear codes are the case
$G=\mathbb F_q^k$ with $G_a$ the kernels of the linear maps. A *general* code need not have
this form.

1. **[proved]** (Coset dichotomy.) Let $H_v=\bigcap_{a\in\mathrm{in}(v)}G_a$, taken over the
   inputs of sink $v$, including co-located sources. For each demanded source $i$:
   - if $H_v\subseteq G_i$, then $X_i$ is a function of the sink's view, and the optimal
     decoder has zero error;
   - otherwise, for every decoder, $\Pr[\hat W_{v,i}\ne W_i]\ge1-1/[H_v:H_v\cap G_i]\ge1/2$.

   *Proof.* Conditioned on the view, which is the coset $gH_v$, the element $g$ is uniform
   on $gH_v$. The demanded symbol $gG_i$ then ranges over the cosets $ghG_i$, $h\in H_v$.
   These are $[H_v:H_v\cap G_i]$ equally likely values, since each fiber is a coset of
   $H_v\cap G_i$ of the same size. If the index is 1 the view determines $X_i$. Otherwise
   any guess is right with probability $1/[H_v:H_v\cap G_i]\le1/2$. ∎
2. **[proved]** Any group network code whose overall error probability is below $1/2$ is a
   zero-error code. Consequently $C_\varepsilon^{\rm grp}(\mathcal N)=C_0^{\rm grp}(\mathcal N)\le C_0(\mathcal N)$,
   where the superscript means rates achievable with group network codes. In particular
   $C_\varepsilon^{\rm lin}=C_0^{\rm lin}$ for linear codes over any field.
   *Proof.* The overall error probability is at least the error for any single $(v,i)$.
   Apply Claim 1. ∎
3. **[proved]** If $C_\varepsilon(\mathcal N)=\sup$ of rates of vanishing-error group or
   linear codes, then $C_0(\mathcal N)=C_\varepsilon(\mathcal N)$. This covers every
   instance where linear coding is optimal: multicast, multi-source multicast, and the
   catalog's routing-certificate class. It also shows that a separating instance must have
   **nonlinear** vanishing-error codes beating all group codes. Such an instance must be at
   least as exotic as the Dougherty–Freiling–Zeger insufficiency examples. Their nonlinear
   rate-1 code there is itself zero-error, so those networks do not separate.
4. **[sketch]** (Sufficient condition.) Let $h^\star$ attain $C_\varepsilon$ in the
   Yan–Yeung–Zhang form $\overline{\mathrm{con}}(\Gamma^*\cap C_I\cap C_T)\cap C_D$. Suppose
   there are group-characterizable vectors $h_k=\log|G^{(k)}:G^{(k)}_\cdot|$ that satisfy
   $C_I$, $C_T$ **and** $C_D$ exactly and have $h_k/c_k\to h^\star$. Then $C_0=C_\varepsilon$.
   *Sketch.* The subgroup data of $h_k$ is a group network code. Exact $C_I$ means
   independent sources. Exact $C_T$ means valid encoders. Exact $C_D$ means zero-error
   decoding, since entropy zero is index one. The source rates and edge loads are
   $h_k(s)/c_k\to h^\star(s)$ and $h_k(e)/c_k\to h^\star(e)$. Two loose ends remain. First,
   rounding to the block model's integer edge alphabets $2^t$: pad by taking direct powers
   $G^m$ and time-sharing. Second, the message size must be exactly
   $\lfloor 2^{tR}\rfloor$: use sub-messages. ∎
   Chan–Yeung density gives group approximations satisfying the constraints only
   *approximately*. By Claim 1, a group vector with approximate but not exact $C_D$
   corresponds to a code with error at least $1/2$. So the density theorem alone cannot
   close the gap, and the exactness is exactly the open content.

## Details

Claim 1 uses no commutativity. For nonabelian $G$, cosets $gH$ and the counting of fibers
work the same way with left cosets. The bound $1-1/[H_v:H_v\cap G_i]$ is attained by MAP
decoding.

## Verification

Self-checked; Claims 1–3 are short counting arguments. Claim 4 is a sketch; the
integer-rounding bookkeeping is routine but not written out. No independent reviewer.

## Dead ends

- **Using Chan–Yeung density directly.** Approximate group vectors violate $C_D$ by a
  positive index, which by Claim 1 means error probability at least $1/2$, not small. Density
  in $\overline{\Gamma^*}$ is therefore useless for this problem without exact constraint
  satisfaction.

## References

- T. H. Chan, R. W. Yeung, "On a relation between information inequalities and group theory,"
  IEEE Trans. IT 48(7), 2002.
- R. Dougherty, C. Freiling, K. Zeger, "Insufficiency of linear coding in network information
  flow," IEEE Trans. IT 51(8), 2005.
- M. Langberg, M. Effros, "Network coding: Is zero error always possible?" Allerton 2011.
- X. Yan, R. W. Yeung, Z. Zhang, IEEE Trans. IT 58(9), 2012.
- Prior attempts: `2026-12-02-codex-open-codes.md` (rectangle covers) and
  `2026-12-03-codex-attack-edge-removal.md` (expurgation exponent min(R,E), routing
  certificate class).
- Novelty: the linear-code case of Claim 2 is surely folklore. I found no statement of the
  group-characterizable dichotomy as a constraint on separating instances in the sources
  above. No literature search beyond these was made.
